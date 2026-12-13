import VerifiedTalmud.Catalog

namespace Talmud.IncenseInference
open Catalog

/- SOURCE: Yoma 48a:9–11.
MODELING: Test the two provisional bridges explaining Shimi bar Ashi’s appeal to the contact rule. The conclusion concerns susceptibility to improper thought, without independently endorsing either bridge. -/

def chain (p : Person) (touch : Prop) (overnight : Prop) (thought : Prop) := p=«rav-shimi-b-ashi» ∧ ((touch → overnight) ∧ (overnight → thought))

theorem criterion (touch : Prop) (overnight : Prop) (thought : Prop) (h : chain «rav-shimi-b-ashi» touch overnight thought) (t : touch) : thought := by
  unfold chain at *
  grind

theorem consequence (touch : Prop) (overnight : Prop) (thought : Prop) (t : touch) (u : ¬thought) : ¬chain «rav-shimi-b-ashi» touch overnight thought ∧ (¬(touch → overnight) ↔ ¬overnight) ∧ (¬(overnight → thought) ↔ overnight) := by
  unfold chain at *
  grind

end Talmud.IncenseInference
