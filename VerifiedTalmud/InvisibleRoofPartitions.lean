import VerifiedTalmud.Catalog

namespace Talmud.InvisibleRoofPartitions
open Catalog
set_option autoImplicit false

def roof (p : Person) (v : Prop) (d w : Nat) := d≤w ∧ (p=«shmuel-(amora)» ∨ (p=«rav» ∧ (v ∨ d≤4)))

theorem gap (v : Prop) (d w : Nat) : (roof «shmuel-(amora)» v d w ∧ ¬roof «rav» v d w) ↔ d≤w ∧ ¬v ∧ 4<d := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold roof at *
  grind

theorem agreement (v : Prop) (w : Nat) : ((∀ d : Nat, roof «shmuel-(amora)» v d w ↔ roof «rav» v d w) ↔ v ∨ w≤4) := by
  have distinct : «shmuel-(amora)» ≠ «rav» := by decide
  unfold roof
  constructor
  · intro h
    have z := h w
    grind
  · intro h d
    grind

end Talmud.InvisibleRoofPartitions
