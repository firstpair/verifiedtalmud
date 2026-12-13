import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 27a:15-16. Rabbah reports an explanation of Rabbi Shimon’s ruling by loss of even one constituent of a minimal ladleful.
MODEL: Test the proposed local nullification as a subtraction from positive initial content. Do not assume every mixture achieves it or rule on the competing objection.
-/
namespace Talmud.LadlefulLocalLoss
open Catalog

def test (v w : Person) (n l k : Nat) := v=«rabbah-b-nachmani» ∧ w=«shimon-bar-yochai» ∧ (0<k ∧ l≤n ∧ k≤n-l)

theorem criterion (n l k : Nat) (q : 0<k) (h : l≤n) (s : k≤n) :
    test «rabbah-b-nachmani» «shimon-bar-yochai» n l k ↔ l≤n-k := by
  simp [test,«rabbah-b-nachmani»,«shimon-bar-yochai»] at * <;> omega

theorem boundary (n l : Nat) (q : 0<n) :
    test «rabbah-b-nachmani» «shimon-bar-yochai» n l n ↔ l=0 := by
  simp [test,«rabbah-b-nachmani»,«shimon-bar-yochai»] at * <;> omega

end Talmud.LadlefulLocalLoss
