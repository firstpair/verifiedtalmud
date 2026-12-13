import VerifiedTalmud.Catalog

namespace Talmud.LenientWidow
open Catalog

/- SOURCE: Kiddushin 75a:8.
MODELING: Hisda’s inference from the most lenient position uses monotonicity across positions for this eligibility question. -/

def test (p : Person) (daughter : Prop) (widow : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (daughter ↔ widow)

def orderRule (p : Person) (widow : Prop) (stricter : Prop) := p=«rav-chisda» ∧ (stricter → widow)

theorem commonExclusion (daughter : Prop) (widow : Prop) (stricter : Prop) : test «rabban-shimon-b-gamliel-(ii)» daughter widow → orderRule «rav-chisda» widow stricter → ¬daughter → ¬widow ∧ ¬stricter := by
  unfold test orderRule at *
  grind

theorem orderNecessary  : test «rabban-shimon-b-gamliel-(ii)» False False ∧ ¬orderRule «rav-chisda» False True := by
  unfold test orderRule at *
  grind

end Talmud.LenientWidow
