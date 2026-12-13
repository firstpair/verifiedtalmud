import VerifiedTalmud.Catalog

namespace Talmud.ProofAsymmetry
open Catalog

/- SOURCE: Sanhedrin 24a:1–2.
MODELING: Rava objects to the irreversible loss from extending a proved objection to the other class without replacement. Model only this objection. -/

def loss (p : Person) (judgesProved : Prop) (witnessesProved : Prop) (otherCourt : Prop) (otherWitnesses : Prop) := p=rava ∧ ((judgesProved ∧ ¬witnessesProved ∧ ¬otherWitnesses) ∨ (witnessesProved ∧ ¬judgesProved ∧ ¬otherCourt))

theorem unequalAlternatives (judgesProved : Prop) (witnessesProved : Prop) (otherCourt : Prop) (otherWitnesses : Prop) : otherCourt → ¬otherWitnesses → (loss rava judgesProved witnessesProved otherCourt otherWitnesses ↔ judgesProved ∧ ¬witnessesProved) := by
  unfold loss at *
  grind

theorem restoredSymmetry (judgesProved : Prop) (witnessesProved : Prop) (otherCourt : Prop) (otherWitnesses : Prop) : otherCourt → otherWitnesses → ¬loss rava judgesProved witnessesProved otherCourt otherWitnesses := by
  unfold loss at *
  grind

end Talmud.ProofAsymmetry
