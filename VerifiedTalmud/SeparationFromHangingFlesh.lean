import VerifiedTalmud.Catalog
/-! 74a:1. The statement begun on 73b treats the citation concerning hanging limbs and flesh as support for rabbinic separation. Holding the circumstances of the preceding baraita fixed, only the rabbinic requirement remains. -/
namespace Talmud.SeparationFromHangingFlesh
open Catalog

def words : List String := ["אין", "בהן", "אלא", "מצות", "פרוש", "בלבד"]

abbrev abstain586 (torah rabbinic : Bool) := torah || rabbinic

theorem textualCase  :
    ((words.drop 0).take 6 = ["אין", "בהן", "אלא", "מצות", "פרוש", "בלבד"]) ∧
    (abstain586 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 3).take 3 = ["מצות", "פרוש", "בלבד"]) ∧
    (abstain586 false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SeparationFromHangingFlesh
