import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 49b:2. The baraita orders successive fallback categories when the preceding match cannot be found.
MODEL: Model selection of the least available rank among the five positively enumerated alternatives, describing only the passage’s hierarchy. Number the categories one through five.
-/
namespace Talmud.FirstAvailableFamilyRank
open Catalog

def test (a : Nat → Prop) (i : Nat) := 1≤i ∧ i≤5 ∧ a i ∧ ∀ j, 1≤j → j<i → ¬a j

theorem criterion (a : Nat → Prop) (i j : Nat) (h : test a i) (k : test a j) :
    i=j := by
  unfold test at *
  grind

theorem boundary (a b : Nat → Prop) (i j : Nat) (h : test a i) (k : test b j) (q : ∀ n, a n → b n) :
    j≤i := by
  unfold test at *
  grind

end Talmud.FirstAvailableFamilyRank
