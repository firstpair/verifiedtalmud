import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 9b:21. Rabbi Hama son of Rabbi Hanina interprets the first stirring of the spirit as the onset of fulfillment of Jacob’s prophecy.
MODEL: Model the onset as a first occurrence of fulfillment, rather than a claim of completion or persistence. Preserve the distinction between predicting earlier and already being fulfilled. No absolute dates are assigned.
-/
namespace Talmud.ProphecyBeginningAndFulfillment
open Catalog

def test (v w : Person) (p s : Nat) (f : Nat → Prop) := v=«rabbi-hama-b-r-hanina» ∧ w=«jacob» ∧ p<s ∧ f s ∧ (∀ t, t<s → ¬f t)

theorem criterion (p s r : Nat) (f : Nat → Prop) (h : test «rabbi-hama-b-r-hanina» «jacob» p s f) (q : test «rabbi-hama-b-r-hanina» «jacob» p r f) :
    s=r := by
  rcases h with ⟨_,_,_,h,k⟩
  rcases q with ⟨_,_,_,q,t⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt fun e => k r e q) (Nat.le_of_not_gt fun e => t s e h)

theorem boundary (p s : Nat) (h : p<s) :
    test «rabbi-hama-b-r-hanina» «jacob» p s (fun n => n=s) ∧ test «rabbi-hama-b-r-hanina» «jacob» p s (fun n => s≤n) := by
  simp [test] <;> grind

end Talmud.ProphecyBeginningAndFulfillment
