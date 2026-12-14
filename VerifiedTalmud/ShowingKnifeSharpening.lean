import VerifiedTalmud.Catalog
/-! 28b:3–4. A true flag marks the permitting view of Rav Mari son of Rav Bizna, a false flag the view of the Rabbis. Rav Yosef’s middle position is not modeled. The flags record that the knife has become dull and that it still cuts under pressure. -/
namespace Talmud.ShowingKnifeSharpening
open Catalog

def paragraph3 : List String := ["איבעיא", "להו", "מהו", "להראות", "סכין", "לחכם", "ביום", "טוב", "רב", "מרי", "בריה", "דרב", "ביזנא", "שרי", "ורבנן", "אסרי", "ורב", "יוסף", "אמר", "תלמיד", "חכם", "רואה", "לעצמו", "ומשאילה", "לאחרים"]
def paragraph4 : List String := ["ואמר", "רב", "יוסף", "סכין", "שעמדה", "מותר", "לחדדה", "ביום", "טוב", "והני", "מילי", "הוא", "דפסקא", "אגב", "דוחקא"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayShow (permits : Bool) := permits
abbrev maySharpen (dull cutsWithPressure : Bool) := dull && cutsWithPressure

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 1 = ["יוסף"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 8 = ["רב", "מרי", "בריה", "דרב", "ביזנא", "שרי", "ורבנן", "אסרי"]) ∧
    (mayShow a ≠ mayShow b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 6 = ["סכין", "שעמדה", "מותר", "לחדדה", "ביום", "טוב"] ∧
     (words.drop 34).take 6 = ["והני", "מילי", "הוא", "דפסקא", "אגב", "דוחקא"]) ∧
    (maySharpen d p = true ↔ d = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.ShowingKnifeSharpening
