import VerifiedTalmud.Catalog

namespace Talmud.GourdInclusion
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 2:8:9.
MODELING: Judah haNasi’s inclusion as reported by Abba Mari. Model coverage of the named pair as entailing the additional species. -/

def includeRule (p : Person) (melon : Prop) (bean : Prop) (pumpkin : Prop) := p=rabi ∧ (melon → bean → pumpkin)

theorem counterexample (melon : Prop) (bean : Prop) (pumpkin : Prop) : includeRule rabi melon bean pumpkin → ¬pumpkin → ¬melon ∨ ¬bean := by
  unfold includeRule at *
  grind

theorem redundantExtension (melon : Prop) (bean : Prop) (pumpkin : Prop) : includeRule rabi melon bean pumpkin → (melon ∧ bean ↔ melon ∧ bean ∧ pumpkin) := by
  unfold includeRule at *
  grind

end Talmud.GourdInclusion
