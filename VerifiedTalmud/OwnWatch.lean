import VerifiedTalmud.Catalog

namespace Talmud.OwnWatch
open Catalog

/- SOURCE: Taanit 28b:2.
MODELING: Ashi’s inference and the clarification that only the offering’s own watch should be displaced. Test the proposed precedence relation only. -/

def stronger (p : Person) (own : Prop) (other : Prop) := p=«rav-ashi» ∧ (other → own)

def clarified (own : Prop) (other : Prop) := own ∧ ¬other

theorem noConflict (own : Prop) (other : Prop) : clarified own other → stronger «rav-ashi» own other ∧ ¬other := by
  unfold stronger clarified at *
  grind

theorem unansweredIssue (own : Prop) : own → stronger «rav-ashi» own True ∧ stronger «rav-ashi» own False := by
  unfold stronger at *
  grind

end Talmud.OwnWatch
