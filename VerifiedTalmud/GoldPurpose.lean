import VerifiedTalmud.Catalog

namespace Talmud.GoldPurpose
open Catalog
set_option autoImplicit false

def gold (p : Person) (l r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬l ∧ r

theorem refute (l r : Prop) (x : gold «rabbi-yochanan-b-napacha» l r) : ¬(r → l) ∧ ¬(¬l → ¬r) := by
  unfold gold at *
  grind

theorem noCommon (l r : Prop) (x : gold «rabbi-yochanan-b-napacha» l r) : ¬∃ b : Prop, (b ↔ l) ∧ (b ↔ r) := by
  unfold gold at *
  grind

end Talmud.GoldPurpose
