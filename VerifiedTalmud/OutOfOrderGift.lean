import VerifiedTalmud.Catalog

namespace Talmud.OutOfOrderGift
open Catalog

/- SOURCE: Temurah 5b:14–15.
MODELING: Analyze Rava’s proposed exception for precedence of teruma over first fruits. Compare the normal order test with the expanded effectiveness test on distinct times. -/

def effective (p : Person) (gift fruits : Nat) (exception : Prop) := p=rava ∧ (fruits<gift ∨ (gift<fruits ∧ exception))

theorem criterion (gift fruits : Nat) : effective rava gift fruits True ∧ ¬effective rava gift fruits False ↔ gift<fruits := by
  unfold effective at *
  grind

theorem consequence (gift fruits : Nat) (exception : Prop) (h : gift≠fruits) : effective rava gift fruits exception ∧ effective rava fruits gift exception ↔ exception := by
  unfold effective at *
  grind

end Talmud.OutOfOrderGift
