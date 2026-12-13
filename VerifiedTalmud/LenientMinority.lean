import VerifiedTalmud.Catalog

namespace Talmud.LenientMinority
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:2:4.
MODELING: Test the proposed scope of the rationale for following Meir. Plural marks opposition by the sages rather than a single authority. -/

def narrow (rabbinic : Prop) (lenient : Prop) (plural : Prop) := rabbinic ∧ lenient ∧ ¬plural

def broad (p : Person) (rabbinic : Prop) (lenient : Prop) := p=«rabbi-meir» ∧ rabbinic ∧ lenient

theorem newlyCovered (rabbinic : Prop) (lenient : Prop) (plural : Prop) : broad «rabbi-meir» rabbinic lenient ∧ ¬narrow rabbinic lenient plural ↔ rabbinic ∧ lenient ∧ plural := by
  unfold narrow broad at *
  grind

theorem reasonForFailure (rabbinic : Prop) (lenient : Prop) (plural : Prop) : ¬plural → (¬narrow rabbinic lenient plural ↔ ¬broad «rabbi-meir» rabbinic lenient) := by
  unfold narrow broad at *
  grind

end Talmud.LenientMinority
