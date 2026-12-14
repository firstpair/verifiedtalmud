import VerifiedTalmud.Catalog
/-! 16b:6. A true flag places the knife above the animal’s neck. The concern is pressing rather than drawing the knife. Compare arrangements by position alone. -/
namespace Talmud.KnifeAboveNeckBelow
open Catalog

def words : List String := ["אמר", "מר", "נעץ", "סכין", "בכותל", "ושחט", "בה", "שחיטתו", "כשרה", "אמר", "רב", "ענן", "אמר", "שמואל", "לא", "שנו", "אלא", "שהסכין", "למעלה", "וצואר", "בהמה", "למטה", "אבל", "סכין", "למטה", "וצואר", "בהמה", "למעלה", "חיישינן", "שמא", "ידרוס"]

abbrev valid (knifeAbove : Bool) := knifeAbove

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 11).take 1 = ["ענן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 8 = ["לא", "שנו", "אלא", "שהסכין", "למעלה", "וצואר", "בהמה", "למטה"]) ∧
    (valid k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 9 = ["אבל", "סכין", "למטה", "וצואר", "בהמה", "למעלה", "חיישינן", "שמא", "ידרוס"]) ∧
    (valid a = valid b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KnifeAboveNeckBelow
