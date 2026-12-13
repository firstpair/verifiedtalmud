import VerifiedTalmud.Catalog

namespace Talmud.BuildingLead
open Catalog
set_option autoImplicit false

/- A permissive reading of the advance preparation window. -/
def window (p : Person) (delivery work : Nat) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧ delivery ≤ work ∧ work ≤ delivery + 30

theorem single_delivery (a b : Nat) (ordered : a ≤ b) :
    (∃ d, window «rabban-shimon-b-gamliel-(ii)» d a ∧
      window «rabban-shimon-b-gamliel-(ii)» d b) ↔ b ≤ a + 30 := by
  simp only [window, true_and]
  constructor
  · rintro ⟨d,h,g⟩
    omega
  · exact fun h => ⟨a,by omega,by omega⟩

theorem full_span (a d : Nat)
    (h : window «rabban-shimon-b-gamliel-(ii)» d a)
    (g : window «rabban-shimon-b-gamliel-(ii)» d (a+30)) :
    d = a := by
  unfold window at *
  omega

end Talmud.BuildingLead
