import VerifiedTalmud.Catalog

namespace Talmud.CounterexampleAmount
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:3:1–3.
MODELING: Meir’s counterexamples compare the two hundred and one hundred awards with the proposed single physical criterion. Test only those examples. -/

def counterexampleAmount (p : Person) (criterionMet : Prop) (amount : Nat) := p=«rabbi-meir» ∧ ((¬criterionMet ∧ amount=200) ∨ (criterionMet ∧ amount=100))

theorem criterion (criterionMet : Prop) (amount : Nat) (h : counterexampleAmount «rabbi-meir» criterionMet amount) : amount>100 ↔ ¬criterionMet := by
  unfold counterexampleAmount at *
  grind

theorem consequence (criterionMet : Prop) (amount : Nat) (h : counterexampleAmount «rabbi-meir» criterionMet amount) (b : Nat) (k : counterexampleAmount «rabbi-meir» (¬criterionMet) b) : amount+b=300 := by
  unfold counterexampleAmount at *
  grind

end Talmud.CounterexampleAmount
