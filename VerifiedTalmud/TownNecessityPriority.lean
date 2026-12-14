import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 8:5:5. Rabbi Yose bar Halafta’s son answers the question about precedence of local needs.
MODEL: Allocate a finite supply between towns without waste until demand is met. Assume the local town receives priority before outside claims, a numerical reading of the order of the verse.
-/
namespace Talmud.TownNecessityPriority
open Catalog

def test (s a b x y : Nat) := x≤a ∧ y≤b ∧ x+y=min s (a+b) ∧ (0<y → x=a)

theorem criterion (s a b x y : Nat) (h : test s a b x y) :
    x=min s a ∧ y=min (s-a) b := by
  simp [test] at * <;> grind

theorem boundary (s a b x y : Nat) (h : test s a b x y) :
    x=a ∧ 0<y ∧ y<b ↔ a<s ∧ s<a+b := by
  simp [test] at * <;> grind

end Talmud.TownNecessityPriority
