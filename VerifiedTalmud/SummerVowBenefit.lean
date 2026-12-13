import VerifiedTalmud.Catalog

namespace Talmud.SummerVowBenefit
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 4:4:1.
MODELING: In the vow case compare sharing a bed under Judah’s seasonal qualification with the unqualified allowance, holding all other benefits absent. -/

def summerVowBenefit (p : Person) (bed : Prop) (rainy : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬bed ∨ ¬rainy)

theorem criterion (bed : Prop) : summerVowBenefit «rabbi-yehudah-b-ilai» bed False ∧ ¬summerVowBenefit «rabbi-yehudah-b-ilai» bed True ↔ bed := by
  unfold summerVowBenefit at *
  grind

theorem consequence (bed : Prop) : summerVowBenefit «rabbi-yehudah-b-ilai» bed False ∧ summerVowBenefit «rabbi-yehudah-b-ilai» bed True ↔ ¬bed := by
  unfold summerVowBenefit at *
  grind

end Talmud.SummerVowBenefit
