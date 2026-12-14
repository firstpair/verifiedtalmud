import VerifiedTalmud.Catalog
/-! 82a:10. A true flag marks the buyer who slaughtered first. The pair records avoiding the prohibition and eating meat that day. Rav Yosef reads the Mishnah as a statement about legal precedence. Exactly one of two buyers slaughters first. -/
namespace Talmud.QuickAndRewarded
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "יוסף", "לענין", "דינא", "תנן", "תנא", "אם", "קדם", "השני", "הרי", "זה", "זריז", "ונשכר", "זריז", "דלא", "עבד", "איסורא", "ונשכר", "דקאכיל", "בשרא:"]

abbrev outcome (first : Bool) := (first, first)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 3).take 1 = ["יוסף"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 15).take 7 = ["זריז", "דלא", "עבד", "איסורא", "ונשכר", "דקאכיל", "בשרא:"]) ∧
    (outcome f = (true, true) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 7 = ["אם", "קדם", "השני", "הרי", "זה", "זריז", "ונשכר"]) ∧
    (outcome a ≠ outcome b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.QuickAndRewarded
