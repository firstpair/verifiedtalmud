import VerifiedTalmud.Catalog

namespace Talmud.VesselIntention
open Catalog
set_option autoImplicit false

def sanctifies (p : Person) (v f : Prop) (n : Nat) := p=«zeiri» ∧ (v ∧ f ∧ 0<n)

theorem overflow (v f : Prop) (n k : Nat) (h : 0<n) : (sanctifies «zeiri» v f (n+k) ↔ sanctifies «zeiri» v f n) ∧ (sanctifies «zeiri» v f (n+k) ↔ sanctifies «zeiri» v f 3) := by
  unfold sanctifies at *
  grind

theorem ordinary (v f : Prop) (n : Nat) (h : 3<n) (a : f) : (¬ sanctifies «zeiri» v f n ↔ ¬v) ∧ ¬ sanctifies «zeiri» False f 3 := by
  unfold sanctifies at *
  grind

end Talmud.VesselIntention
