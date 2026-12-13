import VerifiedTalmud.Catalog

namespace Talmud.LowerSheafExplanations
open Catalog

/- SOURCE: Sotah 45b:1–4.
MODELING: Model the lower sheaf only. Rabbi Yehuda's principle excludes a concealed sheaf. Compare denying concealment by the same kind with rejecting that exclusion. Other conditions for forgotten status are assumed. -/

def status (excludes : Prop) (concealed : Prop) (forgotten : Prop) := forgotten ↔ ¬(excludes ∧ concealed)

def principle (p : Person) (excludes : Prop) := p=«rabbi-yehudah-b-ilai» ∧ excludes

theorem sameRuleDifferentCoverage (excludes : Prop) (concealed : Prop) (forgotten : Prop) : status excludes concealed forgotten → principle «rabbi-yehudah-b-ilai» excludes → (forgotten ↔ ¬concealed) := by
  unfold status principle at *
  grind

theorem sameCoverageDifferentRule (excludes : Prop) (concealed : Prop) (forgotten : Prop) : status excludes concealed forgotten → concealed → (forgotten ↔ ¬principle «rabbi-yehudah-b-ilai» excludes) := by
  unfold status principle at *
  grind

end Talmud.LowerSheafExplanations
