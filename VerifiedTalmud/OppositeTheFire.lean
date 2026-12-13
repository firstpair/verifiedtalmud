import VerifiedTalmud.Catalog
/-! 120b:6. Restrict to the two wind conditions compared in the argument about the Sabbath door. -/
namespace Talmud.OppositeTheFire
open Catalog

def allowed (p : Person) (ordinary : Bool) := p = «rav-yehudah-b-yechezkel» && ordinary


theorem pointOfDispute (o : Bool) :
    allowed «rav-yehudah-b-yechezkel» o ≠ allowed «abaye» o ↔ o = true := by cases o <;> decide

theorem agreement (o : Bool) (h : allowed «abaye» o = allowed «rav-yehudah-b-yechezkel» o) :
    allowed «rav-yehudah-b-yechezkel» o = false ∧ o = false := by cases o <;> revert h <;> decide

end Talmud.OppositeTheFire
