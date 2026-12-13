import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 27a:5-6. Rabbah contrasts an unusual wind, an ordinary wind and added intent in counting indemnities.
MODEL: In the ordinary case only add humiliation for deliberate redirection. Let o denote ordinary and i the added intent. Exclude the unexamined combination of unusual wind and intent.
-/
namespace Talmud.WindIndemnitySchedule
open Catalog

def test (v : Person) (o i : Prop) (n : Nat) := v=«rabbah-b-nachmani» ∧ ((¬o ∧ ¬i ∧ n=1) ∨ (o ∧ ¬i ∧ n=4) ∨ (o ∧ i ∧ n=5))

theorem criterion (o i : Prop) (n : Nat) (q : test «rabbah-b-nachmani» o i n) :
    (1<n ↔ o) ∧ (4<n ↔ i) := by
  simp [test] at * <;> grind

theorem boundary (o i a b : Prop) (n m : Nat) (h : test «rabbah-b-nachmani» o i n) (k : test «rabbah-b-nachmani» a b m) (q : n+1=m) :
    o ∧ a ∧ ¬i ∧ b := by
  simp [test] at * <;> grind

end Talmud.WindIndemnitySchedule
