import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 26b:3. Rabbah distinguishes basic damages from the four other heads for an unnoticed object.
MODEL: Compare monetary totals for this case and a hypothetical full schedule, grouping the four additions into two nonnegative pairs.
-/
namespace Talmud.UnawareDamageHeads
open Catalog

def test (v : Person) (d a b p f : Nat) := v=«rabbah-b-nachmani» ∧ (p=d ∧ f=d+a+b)

theorem criterion (d a b p f : Nat) (h : test «rabbah-b-nachmani» d a b p f) :
    (p=f ↔ a=0 ∧ b=0) ∧ f-p=a+b := by
  simp [test] at * <;> grind

theorem boundary (d a b p f k : Nat) (h : test «rabbah-b-nachmani» d a b p f) (q : k≤a) :
    test «rabbah-b-nachmani» d (a-k) (b+k) p f ∧ (test «rabbah-b-nachmani» d (a-k) b p f ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.UnawareDamageHeads
