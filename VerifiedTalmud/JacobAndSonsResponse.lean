import VerifiedTalmud.Catalog

namespace Talmud.JacobAndSonsResponse
open Catalog

/- SOURCE: Pesachim 56a:6–7.
MODELING: In Resh Lakish's narrative use distinct ordered stages for withdrawal, the sons' assurance and Jacob's response. Do not infer that the feared explanation was true. -/

def sequence (p : Person) (loss : Nat) (answer : Nat) (blessing : Nat) := p=«rabbi-shimon-b-lakish» ∧ loss<answer ∧ answer<blessing

theorem noImmediateTransition (loss : Nat) (answer : Nat) (blessing : Nat) : sequence «rabbi-shimon-b-lakish» loss answer blessing → loss+2≤blessing := by
  unfold sequence at *
  grind

theorem ambiguityOfTiming (loss : Nat) (answer : Nat) (blessing : Nat) : sequence «rabbi-shimon-b-lakish» loss answer blessing → ∀ other, sequence «rabbi-shimon-b-lakish» loss other blessing → other≠answer → loss+3≤blessing := by
  unfold sequence at *
  grind

end Talmud.JacobAndSonsResponse
