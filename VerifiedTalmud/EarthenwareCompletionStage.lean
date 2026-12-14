import VerifiedTalmud.Catalog
/-! 32a:9. Let f be the moment the vessel is finished and k the moment it is fired in the kiln, with finishing first. Take a moment x at or after finishing and before firing. Only the earlier threshold has been reached. -/
namespace Talmud.EarthenwareCompletionStage
open Catalog

def words : List String := ["גמ׳", "מאן", "תנא", "דפחיתת", "נר", "מנא", "הוא", "אמר", "רב", "יוסף", "ר'", "מאיר", "היא", "דתניא", "כלי", "חרס", "מאימתי", "מקבל", "טומאה", "משנגמרה", "מלאכתו", "דברי", "ר'", "מאיר", "ר'", "יהושע", "אומר", "משיצרפו", "בכבשן"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 1 = ["יוסף"]) else
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["מאיר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 25).take 1 = ["יהושע"]) else
  false

theorem textualCase (f k t : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 19).take 2 = ["משנגמרה", "מלאכתו"] ∧
     (words.drop 27).take 2 = ["משיצרפו", "בכבשן"]) ∧
    (f < k → (t = f ∨ t = k) → (t < k ↔ t = f)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f k x : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 21).take 6 = ["דברי", "ר'", "מאיר", "ר'", "יהושע", "אומר"]) ∧
    (f < k → f ≤ x → x < k → f ≤ x ∧ ¬ k ≤ x) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EarthenwareCompletionStage
