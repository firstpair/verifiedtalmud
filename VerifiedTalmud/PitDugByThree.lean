import VerifiedTalmud.Catalog
/-! 51a:30. The flag says whether the last only plastered; diggers are numbered 0 to 2. Then the last alone is liable. -/
namespace Talmud.PitDugByThree
open Catalog

def words : List String := ["ת\"ר", "אחד", "החופר", "בור", "עשרה", "ובא", "אחר", "והשלימה", "לכ'", "ובא", "אחר", "והשלימה", "לשלשים", "כולן", "חייבין", "ורמינהו", "אחד", "החופר", "בור", "עשרה", "ובא", "אחר", "וסייד", "וכייד", "האחרון", "חייב"]

abbrev liable2405 (plastered : Bool) (digger : Nat) : Bool := if plastered then digger == 2 else true

theorem textualCase  :
    ((words.drop 1).take 14 = ["אחד", "החופר", "בור", "עשרה", "ובא", "אחר", "והשלימה", "לכ'", "ובא", "אחר", "והשלימה", "לשלשים", "כולן", "חייבין"]) ∧
    (liable2405 false 0 = true ∧ liable2405 false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["ובא", "אחר", "וסייד", "וכייד", "האחרון", "חייב"]) ∧
    (liable2405 true 2 = true ∧ liable2405 true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitDugByThree
