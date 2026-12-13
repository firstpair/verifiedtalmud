import VerifiedTalmud.Catalog

namespace Talmud.TissueColors
open Catalog
set_option autoImplicit false

def tissue (p : Person) (c b i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ i ∨ p=«shmuel-(amora)» ∧ (i → c ∨ b)

theorem outside (c b i : Prop) (x : tissue «rabbi-yehudah-b-ilai» c b i) (y : tissue «shmuel-(amora)» c b i) (z : ¬b) : c := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shmuel-(amora)» := by decide
  unfold tissue at *
  grind

theorem green (b i : Prop) (x : tissue «rabbi-yehudah-b-ilai» False b i) : ¬tissue «shmuel-(amora)» False b i ↔ ¬b := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shmuel-(amora)» := by decide
  unfold tissue at *
  grind

end Talmud.TissueColors
