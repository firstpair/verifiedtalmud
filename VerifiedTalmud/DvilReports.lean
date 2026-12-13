import VerifiedTalmud.Catalog

namespace Talmud.DvilReports
open Catalog
set_option autoImplicit false

/- Compare necessary conditions for attribution, not medical criteria. -/
def filters (reporter : Person) (attributed viable species : Prop) :=
  reporter = «rav-yosef-b-rav-menashya-of-dvil» ∧
    (attributed → viable) ∧ (attributed → species)

theorem excluded (v s : Prop) :
    (∀ a, filters «rav-yosef-b-rav-menashya-of-dvil» a v s → ¬a) ↔ ¬(v ∧ s) := by
  unfold filters
  constructor
  · intro h x
    exact h True ⟨rfl,fun _ => x.1,fun _ => x.2⟩ trivial
  · grind

theorem not_sufficient :
    ∃ v s, filters «rav-yosef-b-rav-menashya-of-dvil» True v s ∧
      filters «rav-yosef-b-rav-menashya-of-dvil» False v s := by
  exact ⟨True,True,by simp [filters]⟩

end Talmud.DvilReports
