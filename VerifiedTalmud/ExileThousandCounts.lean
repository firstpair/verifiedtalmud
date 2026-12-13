import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 6:8:14. Rabbi Berekhiah assigns a thousand each to the two groups while the Rabbis count a thousand altogether.
MODEL: Compare totals with the categories treated as disjoint for this calculation. The identities of their members are left open.
-/
namespace Talmud.ExileThousandCounts
open Catalog

def test (v : Person) (b : Prop) (x y : Nat) := v=«rabbi-berekhyah» ∧ ((b ∧ x=1000 ∧ y=1000 ∨ ¬b ∧ x+y=1000))

theorem criterion (x y a b : Nat) (h : test «rabbi-berekhyah» True x y) (q : test «rabbi-berekhyah» False a b) :
    x+y=2*(a+b) ∧ x≥a ∧ y≥b := by
  simp [test] at * <;> omega

theorem boundary (x y : Nat) (h : test «rabbi-berekhyah» False x y) :
    (x=1000 ↔ y=0) ∧ (x≤500 ∨ y≤500) := by
  simp [test] at * <;> omega

end Talmud.ExileThousandCounts
