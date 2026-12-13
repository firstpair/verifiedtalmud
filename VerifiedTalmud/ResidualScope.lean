import VerifiedTalmud.Catalog

namespace Talmud.ResidualScope
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:8:3.
MODELING: Use Hisda’s cited baraita to compare inclusion in the consumption prohibition with suitability for atonement. Consider life or residual blood from sacred or ordinary animals only. -/

def residualScope (p : Person) (sacred : Prop) (life : Prop) (included : Prop) (suitable : Prop) := p=«rav-chisda» ∧ (included ∧ (suitable ↔ sacred ∧ life))

theorem criterion (sacred : Prop) (life : Prop) (included : Prop) (suitable : Prop) (h : residualScope «rav-chisda» sacred life included suitable) : (included ∧ ¬suitable) ↔ ¬sacred ∨ ¬life := by
  unfold residualScope at *
  grind

theorem consequence (life : Prop) (included : Prop) (suitable : Prop) : residualScope «rav-chisda» True life included suitable ∧ residualScope «rav-chisda» False life included suitable ↔ ¬life ∧ included ∧ ¬suitable := by
  unfold residualScope at *
  grind

end Talmud.ResidualScope
