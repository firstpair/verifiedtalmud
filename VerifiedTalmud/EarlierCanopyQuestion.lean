import VerifiedTalmud.Catalog

namespace Talmud.EarlierCanopyQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:6:4.
MODELING: Test Abun's question about coming of age after the earlier ceremony. In the canopy-only case the initial exclusion constrains minority. Compare reliance on the original ceremony as an extra premise. -/

def minorRule (p : Person) (ceremony : Prop) (mature : Prop) (eligible : Prop) := p=«rabbi-ammi» ∧ (ceremony ∧ ¬mature → ¬eligible)

def carryOver (ceremony : Prop) (mature : Prop) (eligible : Prop) := ceremony ∧ mature → eligible

theorem needForAnAnswer (ceremony : Prop) (mature : Prop) (eligible : Prop) : ceremony → minorRule «rabbi-ammi» ceremony mature eligible → carryOver ceremony mature eligible → (eligible ↔ mature) := by
  unfold minorRule carryOver at *
  grind

theorem ageChangesInference (ceremony : Prop) (mature : Prop) : ceremony → mature → minorRule «rabbi-ammi» ceremony mature True ∧ minorRule «rabbi-ammi» ceremony mature False := by
  unfold minorRule at *
  grind

end Talmud.EarlierCanopyQuestion
