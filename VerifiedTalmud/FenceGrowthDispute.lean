import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:1:15. After three years as a fence Rabbi Jeremiah exempts the new growth and Rabbi Abba obligates it.
MODEL: Count only the disputed addition against a common unaffected base.
-/
namespace Talmud.FenceGrowthDispute
open Catalog

def test (v : Person) (b x p : Nat) := v=«rabbi-yirmeyah» ∧ p=b ∨ v=«rabbi-abba» ∧ p=b+x

theorem criterion (b x p q : Nat) (h : test «rabbi-yirmeyah» b x p) (k : test «rabbi-abba» b x q) :
    q-p=x ∧ (q=p ↔ x=0) := by
  simp [test,«rabbi-yirmeyah»,«rabbi-abba»] at * <;> grind

theorem boundary (b x p q : Nat) (h : test «rabbi-yirmeyah» b x p) (k : test «rabbi-abba» b x q) :
    2*p<q ↔ b<x := by
  simp [test,«rabbi-yirmeyah»,«rabbi-abba»] at * <;> grind

end Talmud.FenceGrowthDispute
