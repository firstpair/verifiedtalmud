import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 64a:18. Rabbah’s ten respondents are exempt even when the first fig sufficed.
MODEL: For the stated ten simultaneous responders count n arrivals before or at relief and r later arrivals. Let l count liable respondents. Compare the declared result with a purely retrospective count. No clinical inference.
-/
namespace Talmud.TenRespondersSurplus
open Catalog

def test (v : Person) (n r l : Nat) := v=«rabbah-b-nachmani» ∧ (0<n ∧ n+r=10 ∧ l=0)

theorem criterion (n r l : Nat) (h : test «rabbah-b-nachmani» n r l) :
    r≤9 ∧ (r=9 ↔ n=1) := by
  simp [test] at * <;> grind

theorem boundary (n r l : Nat) (h : test «rabbah-b-nachmani» n r l) :
    (r=l ↔ n=10) ∧ (n<10 → l<r) := by
  simp [test] at * <;> grind

end Talmud.TenRespondersSurplus
