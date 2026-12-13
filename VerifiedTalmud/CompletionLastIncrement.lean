import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 75b:5. Rabbah and Rabbi Zeira locate liability under the finishing category in completion of work.
MODEL: Assume an ordered project with a fixed finish n and no earlier independent completion. Track which increment first reaches n from progress x. Other categories are outside the model.
-/
namespace Talmud.CompletionLastIncrement
open Catalog

def test (v w : Person) (n x k : Nat) := v=«rabbah-b-nachmani» ∧ w=«rav-zera» ∧ (x<n ∧ n≤x+k)

theorem criterion (n x k : Nat) (h : x<n) :
    test «rabbah-b-nachmani» «rav-zera» n x k ↔ n-x≤k := by
  simp [test,«rabbah-b-nachmani»,«rav-zera»] at * <;> omega

theorem boundary (n x a b : Nat) :
    test «rabbah-b-nachmani» «rav-zera» n x (a+b) ↔ test «rabbah-b-nachmani» «rav-zera» n x a ∨ test «rabbah-b-nachmani» «rav-zera» n (x+a) b := by
  simp [test,«rabbah-b-nachmani»,«rav-zera»] at * <;> omega

end Talmud.CompletionLastIncrement
