import VerifiedTalmud.Catalog
/-! 24a:4–5. The flags mark Rabbi Meir’s view and a vow of urging. Rabbi Meir says the vow stands until the other gives, whatever its purpose. For Rabbi Eliezer ben Ya’akov such urging vows are not vows at all, so the need to say “as if I received it” implies another view; an ordinary vow still binds. He is left unnamed: the catalog has two identical entries for him. -/
namespace Talmud.RabbiMeirUntilHeGives
open Catalog

def paragraph4 : List String := ["תא", "שמע", "האומר", "לחבירו", "קונם", "שאתה", "נהנית", "לי", "אם", "אי", "אתה", "נותן", "לבני", "כור", "של", "חיטין", "ושתי", "חביות", "של", "יין", "רבי", "מאיר", "אומר", "עד", "שיתן", "וחכמים", "אומרים", "אף", "זה", "יכול", "להתיר", "את", "נדרו", "שלא", "על", "פי", "חכם", "שיכול", "לומר", "הריני", "כאילו", "התקבלתי"]
def paragraph5 : List String := ["טעמא", "דאמר", "הריני", "כאילו", "התקבלתי", "הא", "לאו", "הכי", "נדר", "הוא", "מני", "אי", "רבי", "אליעזר", "בן", "יעקב", "נדרי", "זירוזין", "הוי", "אלא", "לאו", "רבנן", "ופליגי"]

def words : List String := paragraph4 ++ paragraph5
abbrev vowBinds (rMeirsView urgingVow : Bool) : Bool := rMeirsView || !urgingVow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 4 = ["רבי", "מאיר", "אומר", "עד"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 5 = ["רבי", "מאיר", "אומר", "עד", "שיתן"]) ∧
    (vowBinds true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 58).take 3 = ["נדרי", "זירוזין", "הוי"]) ∧
    (vowBinds false true = false ∧ vowBinds b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RabbiMeirUntilHeGives
