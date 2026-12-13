import VerifiedTalmud.Catalog

namespace Talmud.WorkerClaim
open Catalog

/- SOURCE: Jerusalem Shevuot 7:1:1–2.
MODELING: Model the partial admission requirement by splitting
the wage claim into a paid and a still-due portion. The value of
the gold denar remains a parameter. Hold the other elements of
the dispute fixed. -/

def partialClaim (source : Person) (asked paid : Nat) :=
  source = «rabbi-yehudah-b-ilai» ∧ 0 < paid ∧ paid < asked

theorem residual (n p : Nat) :
    partialClaim «rabbi-yehudah-b-ilai» n p ↔
      0 < n-p ∧ n-p < n := by
  simp [partialClaim]
  omega

theorem possible (n : Nat) :
    (∃ p, partialClaim «rabbi-yehudah-b-ilai» n p) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨_,_,h⟩
    omega
  · intro h
    exact ⟨1,rfl,by omega⟩

theorem exactRange (gold : Nat) :
    partialClaim «rabbi-yehudah-b-ilai» 50 gold ↔ 1 ≤ gold ∧ gold ≤ 49 := by
  simp [partialClaim]
  omega

theorem coarsening (n k : Nat) :
    (∃ p, partialClaim «rabbi-yehudah-b-ilai» n p ∧ k ≤ p ∧ k ≤ n-p) ↔
      2 * max 1 k ≤ n := by
  constructor
  · rintro ⟨p,a,b,c⟩
    unfold partialClaim at a
    omega
  · intro h
    exact ⟨max 1 k,⟨rfl,by omega⟩,by omega⟩

def reverseInference (sage : Person) (swore pays : Prop) :=
  sage = «rabbi-meir» ∧ (¬ swore → pays)

theorem exclusiveAlternatives (swore pays : Prop) :
    ((swore → ¬ pays) ∧ reverseInference «rabbi-meir» swore pays) ↔
      (swore ↔ ¬ pays) := by
  unfold reverseInference
  grind

theorem oneDirectionOnly :
    ¬ ∀ s p : Prop, (s → ¬ p) → reverseInference «rabbi-meir» s p := by
  exact fun h => (h False False False.elim).2 id

end Talmud.WorkerClaim
