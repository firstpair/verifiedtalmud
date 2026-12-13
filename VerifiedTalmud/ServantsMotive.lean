import VerifiedTalmud.Catalog

namespace Talmud.ServantsMotive
open Catalog
set_option autoImplicit false

def motives (p : Person) (l h r : Prop) := p=«rava» ∧ (¬l ∧ h ∧ r)

theorem counter (l h r : Prop) (x : motives «rava» l h r) : ¬(r → l) ∧ ¬(¬l → ¬r) := by
  unfold motives at *
  grind

theorem alternative (l h r : Prop) (x : motives «rava» l h r) (g : Prop) (k : r → l ∨ g) : g ∧ h ∧ ¬(g → l) := by
  unfold motives at *
  grind

end Talmud.ServantsMotive
