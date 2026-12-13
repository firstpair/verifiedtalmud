import VerifiedTalmud.Catalog

namespace Talmud.SodomGloss
open Catalog
set_option autoImplicit false

def gloss (p : Person) (r w s : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((r → w ∧ ¬s) ∧ (¬r → ¬w ∧ s))

theorem coverage (r w s : Prop) (h : gloss «rav-yehudah-b-yechezkel» r w s) : (w ∨ s) ∧ ¬(w ∧ s) := by
  unfold gloss at *
  grind

theorem reverse (r w s : Prop) (h : gloss «rav-yehudah-b-yechezkel» r w s) : gloss «rav-yehudah-b-yechezkel» (¬r) s w ∧ ¬gloss «rav-yehudah-b-yechezkel» (¬r) w s := by
  unfold gloss at *
  by_cases z : r <;> simp [z] at * <;> grind

end Talmud.SodomGloss
