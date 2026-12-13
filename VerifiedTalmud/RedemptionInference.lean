import VerifiedTalmud.Catalog

namespace Talmud.RedemptionInference
open Catalog

/- SOURCE: Kiddushin 15b:1–2.
MODELING: Compare the proposed inference to Rabbi’s textual limit. Test only the relatives and six-year routes, setting aside Jubilee and other modes. -/

def textual (p : Person) (kinsmen six : Prop) := p=rabi ∧ kinsmen ∧ ¬six
def analogy (kinsmen six : Prop) := kinsmen → six

theorem objection (k s : Prop) : ¬analogy k s ↔ textual rabi k s := by
  unfold textual analogy at *
  grind

theorem impossible : ¬∃ k s, textual rabi k s ∧ analogy k s := by
  unfold textual analogy at *
  grind

end Talmud.RedemptionInference
