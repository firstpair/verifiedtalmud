import VerifiedTalmud.Catalog
/-! 1:7:5. Only the quoted monetary condition, with complete return of the gain. -/
namespace Talmud.WitnessRestitution
open Catalog

def repaid (t : Person) (gain amount : Nat) (_speech : Prop) :=
  t = «rabbi-nehemiyah» ∧ gain = amount

theorem words (g a : Nat) (p q : Prop) : repaid «rabbi-nehemiyah» g a p ↔ repaid «rabbi-nehemiyah» g a q := by rfl

theorem shortfall (a : Nat) (h : a < 200) : ¬ repaid «rabbi-nehemiyah» 200 a True := by
  simp [repaid]
  omega

end Talmud.WitnessRestitution
