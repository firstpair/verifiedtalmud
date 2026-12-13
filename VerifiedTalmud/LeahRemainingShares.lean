import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 60a:12. Leah’s calculation asks what remains for Rachel out of twelve after six and four.
MODEL: Count additional sons of Leah and sons available to Rachel, presuming no other additions and a benchmark of two per handmaid. The miraculous narrative supplies no general rule for prayer.
-/
namespace Talmud.LeahRemainingShares
open Catalog

def test (v w : Person) (l r : Nat) := v=«leah» ∧ w=«rachel» ∧ (6+4+l+r=12)

theorem criterion (l r : Nat) (q : test «leah» «rachel» l r) :
    (2≤r ↔ l=0) ∧ r≤2 := by
  simp [test,«leah»,«rachel»] at * <;> grind

theorem boundary (l r : Nat) (q : test «leah» «rachel» l r) (h : 0<l) :
    r≤1 ∧ (r=1 ↔ l=1) := by
  simp [test,«leah»,«rachel»] at * <;> grind

end Talmud.LeahRemainingShares
