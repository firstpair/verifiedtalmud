import VerifiedTalmud.Catalog

namespace Talmud.CompulsionMatrix
open Catalog
set_option autoImplicit false

def effect (p : Person) (j l v d : Prop) := p=«shmuel-(amora)» ∧ (v ↔ j ∧ l) ∧ (d ↔ j ∨ l)

theorem split (j l v d : Prop) (h : effect «shmuel-(amora)» j l v d) : (d ∧ ¬v ↔ ¬(j ↔ l)) ∧ (v → d) := by
  unfold effect at *
  grind

theorem locate (j l v d : Prop) (h : effect «shmuel-(amora)» j l v d) (a : v ↔ d) : (j ↔ l) ∧ (j ↔ v) := by
  unfold effect at *
  grind

end Talmud.CompulsionMatrix
