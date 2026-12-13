import VerifiedTalmud.Catalog

namespace Talmud.PitchContrast
open Catalog
set_option autoImplicit false

def pitch (p : Person) (b : Prop) := p=«shmuel-(amora)» ∧ ¬b ∨ p=«rav-dimi-of-nehardea» ∧ b

theorem inversion (b : Prop) : (pitch «shmuel-(amora)» b ↔ ¬ pitch «rav-dimi-of-nehardea» b) ∧ (pitch «shmuel-(amora)» b ↔ pitch «rav-dimi-of-nehardea» (¬b)) := by
  have distinct : «shmuel-(amora)» ≠ «rav-dimi-of-nehardea» := by decide
  unfold pitch at *
  grind

theorem extrapolation : ¬(pitch «shmuel-(amora)» False → pitch «shmuel-(amora)» True) ∧ ¬(pitch «rav-dimi-of-nehardea» True → pitch «rav-dimi-of-nehardea» False) := by
  have distinct : «shmuel-(amora)» ≠ «rav-dimi-of-nehardea» := by decide
  unfold pitch at *
  grind

end Talmud.PitchContrast
