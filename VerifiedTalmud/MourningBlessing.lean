import VerifiedTalmud.Catalog
/-! 46b:2–4. Compare only the two disputed components, using the Gemara’s correction of the first report. The independent inference about the origin of the blessing is conditional on omission. -/
namespace Talmud.MourningBlessing
open Catalog

def mentions (p : Person) (good judge : Prop) :=
  (p = «rabbi-akiva» ∧ ¬ good ∧ judge) ∨ (p = «mar-zutra» ∧ good ∧ judge)

theorem common (p : Person) (g j : Prop) (h : mentions p g j) : j := by
  unfold mentions at h
  grind

theorem distinguish (p : Person) (g j : Prop) (h : mentions p g j) :
    (g ↔ p = «mar-zutra») ∧ (¬ g ↔ p = «rabbi-akiva») := by
  have d : «rabbi-akiva» ≠ «mar-zutra» := by decide
  unfold mentions at h
  grind

theorem depends (g j obligatory : Prop) (h : mentions «rabbi-akiva» g j)
    (premise : obligatory → g) : ¬ obligatory := by
  exact fun f => ((distinguish _ _ _ h).2.mpr rfl) (premise f)

end Talmud.MourningBlessing
