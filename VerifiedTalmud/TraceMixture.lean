import VerifiedTalmud.Catalog

namespace Talmud.TraceMixture
open Catalog
set_option autoImplicit false

def leaven (p : Person) (t s b : Prop) := p=«rav» ∧ (b ↔ t ∨ s) ∨ p=«shmuel-(amora)» ∧ (b ↔ t ∧ s)

theorem gap (t s : Prop) : (leaven «rav» t s True ∧ leaven «shmuel-(amora)» t s False) ↔ ¬(t ↔ s) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold leaven at *
  grind

theorem order (t s a b : Prop) (x : leaven «rav» t s a) (y : leaven «shmuel-(amora)» t s b) : (b → a) ∧ (¬a → ¬s ∧ ¬t) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold leaven at *
  grind

end Talmud.TraceMixture
