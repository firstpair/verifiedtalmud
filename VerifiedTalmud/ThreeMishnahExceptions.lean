import VerifiedTalmud.Catalog

namespace Talmud.ThreeMishnahExceptions
open Catalog

/- SOURCE: Ketubot 77a:7.
MODELING: Use Rabbah bar bar Hana's report of Yohanan on Rabban Shimon ben Gamliel only as a sufficient rule outside three exceptions. Other traditions about Yohanan remain separate. -/

def general (p : Person) (taught : Prop) (guarantor : Prop) (sidon : Prop) (lastProof : Prop) (followed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (taught ∧ ¬guarantor ∧ ¬sidon ∧ ¬lastProof → followed)

theorem constraintOnCounterreports (taught : Prop) (guarantor : Prop) (sidon : Prop) (lastProof : Prop) (followed : Prop) : general «rabbi-yochanan-b-napacha» taught guarantor sidon lastProof followed → taught → ¬followed → ¬guarantor → ¬sidon → lastProof := by
  unfold general at *
  grind

theorem exceptionIsNotReversal (taught : Prop) (guarantor : Prop) (sidon : Prop) (lastProof : Prop) : guarantor ∨ sidon ∨ lastProof → general «rabbi-yochanan-b-napacha» taught guarantor sidon lastProof True ∧ general «rabbi-yochanan-b-napacha» taught guarantor sidon lastProof False := by
  unfold general at *
  grind

end Talmud.ThreeMishnahExceptions
