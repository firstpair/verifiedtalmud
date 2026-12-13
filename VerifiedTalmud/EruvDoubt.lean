import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Eruvin 3:4:1,4. DISPUTE The Mishnah pairs Meir with Judah. The reported distinction concerns an additional allowance of two thousand cubits towards home. -/
namespace Talmud.EruvDoubt
open Catalog

def uncertain (p : Person) := p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai»
def grant (p : Person) (affirmative : Prop) := p = «rabbi-yehudah-b-ilai» ∨ (p = «rabbi-meir» ∧ affirmative)
theorem separation (a : Prop) : grant «rabbi-yehudah-b-ilai» a ∧ ¬grant «rabbi-meir» a ↔ ¬a := by
  simp [grant,show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide]
theorem stable (p : Person) (h : uncertain p) :
    (∀ a : Prop, grant p a) ↔ p = «rabbi-yehudah-b-ilai» := by
  constructor
  · intro g
    simpa [grant] using g False
  · rintro rfl a
    exact Or.inl rfl
theorem cannotInfer : ¬(∀ p, uncertain p → grant p False) := by
  intro h
  have n := h «rabbi-meir» (Or.inl rfl)
  simp [grant,show «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» by decide] at n

end Talmud.EruvDoubt
