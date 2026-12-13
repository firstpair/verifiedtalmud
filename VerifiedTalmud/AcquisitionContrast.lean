import VerifiedTalmud.Catalog
/-! 13a:18. Abaye’s reading at this stage of the argument isolates the two methods in the proposed contrast. -/
namespace Talmud.AcquisitionContrast
open Catalog

inductive Mode where | pulling | payment deriving DecidableEq
def method (p : Person) (fellow : Bool) : Option Mode :=
  if p = «abaye» then some (if fellow then .pulling else .payment) else none
theorem recover (a b : Bool) : method «abaye» a = method «abaye» b ↔ a = b := by cases a <;> cases b <;> decide
theorem exhaustive (m : Mode) : ∃ b, method «abaye» b = some m := by
  cases m
  · exact ⟨true,by decide⟩
  · exact ⟨false,by decide⟩

end Talmud.AcquisitionContrast
