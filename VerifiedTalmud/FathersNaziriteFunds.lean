import VerifiedTalmud.Catalog

namespace Talmud.FathersNaziriteFunds
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 4:6:1.
MODELING: Restrict to a father who left undifferentiated funds and a son with a nazirite term. In Rabbi Yose's two cases the son was already a nazir or declared only after the death. Exclude simultaneous events and hold the other qualifications fixed. -/

def rule (p : Person) (vow : Nat) (death : Nat) (adopted : Prop) := p=«rabbi-yose-b-chalafta» ∧ (vow<death → adopted) ∧ (death<vow → ¬adopted)

theorem inferringSequence (vow : Nat) (death : Nat) (adopted : Prop) : rule «rabbi-yose-b-chalafta» vow death adopted → vow≠death → (adopted ↔ vow<death) ∧ (¬adopted ↔ death<vow) := by
  unfold rule at *
  grind

theorem boundaryOfTheEvidence (vow : Nat) (death : Nat) : rule «rabbi-yose-b-chalafta» vow death True ∧ rule «rabbi-yose-b-chalafta» vow death False ↔ vow=death := by
  unfold rule at *
  grind

end Talmud.FathersNaziriteFunds
