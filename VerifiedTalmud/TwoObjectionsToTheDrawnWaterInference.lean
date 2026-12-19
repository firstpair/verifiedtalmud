import VerifiedTalmud.Catalog
/-! 66a:8. The suggested account for Rabbi Eliezer puts plain wooden boards under rabbinic impurity and needs drawn water on the Torah side of the contrast. Test that proposed explanation alone. The received rule makes the drawn water restriction rabbinic. Rabbi Yosei ben Ḥanina reports a metal board. Either correction by itself disables the proposed contrast. -/
namespace Talmud.TwoObjectionsToTheDrawnWaterInference
open Catalog

def words : List String := ["מכלל", "דשאיבה", "דאורייתא"]

def context66ap7 : List String := ["לעולם", "רבי", "אליעזר", "היא", "ושאני", "פשוטי", "כלי", "עץ", "דטומאה", "דרבנן"]
def context66bp1 : List String := ["והא", "קיימא", "לן", "דרבנן", "ועוד", "האמר", "ר'", "יוסי", "בן", "ר'", "חנינא", "בדף", "של", "מתכת", "מחלוקת"]
def contrast (wooden drawnByTorah : Bool) := wooden && drawnByTorah
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context66ap7.drop 1).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context66bp1.drop 6).take 5 = ["ר'", "יוסי", "בן", "ר'", "חנינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["מכלל", "דשאיבה", "דאורייתא"]) ∧
    (((context66ap7.drop 4).take 6 = ["ושאני", "פשוטי", "כלי", "עץ", "דטומאה", "דרבנן"]) ∧ (contrast true d = true ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 3 = ["מכלל", "דשאיבה", "דאורייתא"]) ∧
    (((context66bp1.drop 0).take 4 = ["והא", "קיימא", "לן", "דרבנן"] ∧ (context66bp1.drop 11).take 4 = ["בדף", "של", "מתכת", "מחלוקת"]) ∧ (contrast w false = false ∧ contrast false d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.TwoObjectionsToTheDrawnWaterInference
