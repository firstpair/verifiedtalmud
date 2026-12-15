import VerifiedTalmud.Catalog
/-! 58b:1–3. The flags mark a casual meal and produce subject to tithes. He may eat a casual meal from them without tithing; a fixed meal of tithable produce needs tithing. The flags mark Rabbi Shimon ben Elazar’s view and that permitted growth nullifies the forbidden part. After the Sabbatical Year they are permitted, which the Gemara reads as permitted growth nullifying the forbidden; without his view the model does not permit them. -/
namespace Talmud.WeedingWithASamaritan
open Catalog

def paragraph1 : List String := ["המנכש", "עם", "הכותי", "בחסיות", "אוכל", "מהן", "אכילת", "עראי", "ומעשרן", "ודאי"]
def paragraph2 : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "אם", "ישראל", "חשוד", "על", "השביעית", "למוצאי", "שביעית", "מותר", "למימרא", "דגידולי", "היתר", "מעלין", "את", "האיסור", "ודלמא", "בדבר", "שזרעו", "כלה", "הא", "תניא", "אלו", "הן", "חסיות", "כגון", "הלוף", "השום", "והבצלים"]
def paragraph3 : List String := ["ודלמא", "במדוכנין", "חשוד", "על", "השביעית", "קתני", "ודלמא", "בתערובת", "המנכש", "קתני"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayEatUntithed (casualMeal produceTithable : Bool) : Bool := casualMeal || !produceTithable
abbrev permittedAfterSabbatical (rSbEsView growthElevates : Bool) : Bool := rSbEsView && growthElevates

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 10).take 5 = ["רבי", "שמעון", "בן", "אלעזר", "אומר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 4).take 4 = ["אוכל", "מהן", "אכילת", "עראי"]) ∧
    (mayEatUntithed true t = true ∧ mayEatUntithed false true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 20).take 3 = ["למוצאי", "שביעית", "מותר"]) ∧
    (permittedAfterSabbatical true true = true ∧ permittedAfterSabbatical false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.WeedingWithASamaritan
