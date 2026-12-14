import VerifiedTalmud.Catalog

namespace Talmud.OathFormulaLimits
open Catalog

/- SOURCE: Nedarim 15b:13.
MODELING: Use only the listed negative oaths and permitted offering formulas. Avoid extrapolation to all vows. -/

def rule (ordinaryOath : Prop) (listedVow : Prop) (prohibited : Prop) := (ordinaryOath → prohibited) ∧ (listedVow → ¬prohibited)

theorem disjointForms (ordinaryOath : Prop) (listedVow : Prop) (prohibited : Prop) : rule ordinaryOath listedVow prohibited → ¬(ordinaryOath ∧ listedVow) := by
  unfold rule at *
  grind

theorem reconstructionRequiresCoverage (ordinaryOath : Prop) (listedVow : Prop) (prohibited : Prop) : rule ordinaryOath listedVow prohibited → ordinaryOath ∨ listedVow → (ordinaryOath ↔ prohibited) ∧ (listedVow ↔ ¬prohibited) := by
  unfold rule at *
  grind

end Talmud.OathFormulaLimits
