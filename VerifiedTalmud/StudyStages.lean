import VerifiedTalmud.Catalog

namespace Talmud.StudyStages
open Catalog
set_option autoImplicit false

def sequence (p : Person) (e c l : Nat) := p=«rava» ∧ (e<c ∧ c≤l)

theorem ordered (e c l : Nat) (h : sequence «rava» e c l) : e<l ∧ e+1≤l := by
  unfold sequence at *
  grind

theorem unique (e c l : Nat) (x : sequence «rava» e c l) (h : l=e+1) : c=l := by
  unfold sequence at *
  grind

end Talmud.StudyStages
