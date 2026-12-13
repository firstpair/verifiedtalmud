import VerifiedTalmud.Catalog

namespace Talmud.WitnessWord
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 6:2:2.
MODELING: Model Ishmael’s lexical convention for a positive witness count. Distinguish the meaning of the word from sufficiency in the negated verse. -/

def enough (p : Person) (one : Prop) (n : Nat) := p=«rabbi-yishmael-b-elisha» ∧ (2≤n ∨ (one ∧ 1≤n))

theorem gap (n : Nat) : enough «rabbi-yishmael-b-elisha» True n ∧ ¬enough «rabbi-yishmael-b-elisha» False n ↔ n=1 := by
  unfold enough at *
  grind

theorem shift (n : Nat) : enough «rabbi-yishmael-b-elisha» False (n+1) ↔ enough «rabbi-yishmael-b-elisha» True n := by
  unfold enough at *
  grind

end Talmud.WitnessWord
