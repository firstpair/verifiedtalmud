import VerifiedTalmud.Catalog

namespace Talmud.PriesthoodCounterinstance
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 6:1:8.
MODELING: Formalize the son's reply to Rabbi's inquiry about priestly descent. Union denotes the disqualifying marriage in the reply, not all possible impediments. -/

def question (p : Person) (father : Prop) := p=rabi ∧ father

def reply (union : Prop) (son : Prop) := union ∧ ¬son

theorem descentAloneFails (father : Prop) (union : Prop) (son : Prop) : question rabi father → reply union son → ¬(father → son) := by
  unfold question reply at *
  grind

theorem repairingTheInference (father : Prop) (union : Prop) (son : Prop) : question rabi father → reply union son → ∀ c : Prop, ((father ∧ c → son) ↔ ¬c) := by
  unfold question reply at *
  grind

end Talmud.PriesthoodCounterinstance
