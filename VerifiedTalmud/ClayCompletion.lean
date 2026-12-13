import VerifiedTalmud.Catalog

namespace Talmud.ClayCompletion
open Catalog

/- SOURCE: Zevachim 22a:9–10.
MODELING: Test liquid clay as the distinguishing supplement in Lakish’s rule. Use only the two implications about drinkability required by the Gemara, not their converses. -/

def target (p : Person) (bath basin quarter : Prop) := p=«rabbi-shimon-b-lakish» ∧ bath ∧ basin ∧ ¬quarter
def clay (drinks bath quarter : Prop) := (drinks → quarter) ∧ (¬drinks → ¬bath)

theorem impossible (d b s q : Prop) (h : clay d b q) : ¬target «rabbi-shimon-b-lakish» b s q := by
  unfold target clay at *
  grind

theorem failure (d b s q : Prop) (h : target «rabbi-shimon-b-lakish» b s q) : ¬(d → q) ↔ (¬d → ¬b) := by
  unfold target at h; grind

end Talmud.ClayCompletion
