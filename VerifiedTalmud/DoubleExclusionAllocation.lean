import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 86a:12-14. Rabbi Yehuda and the Rabbis allocate two limiting expressions differently depending on the prior exclusion.
MODEL: Consider only the two statuses discussed. Let y select Rabbi Yehuda’s reading, s the number of later exclusions spent on full servitude and h those aimed at mixed status. Two on one status restore inclusion i.
-/
namespace Talmud.DoubleExclusionAllocation
open Catalog

def test (v : Person) (y i : Prop) (s h : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (s+h=2 ∧ (y → s=0) ∧ (¬y → s=1) ∧ (i ↔ h=2))

theorem criterion (y i : Prop) (s h : Nat) (q : test «rabbi-yehudah-b-ilai» y i s h) :
    (i ↔ y) ∧ 0<h := by
  have k := q.2.1
  have a := q.2.2.1
  have b := q.2.2.2.1
  rw [q.2.2.2.2]
  by_cases e : y
  · have j := a e
    simp [e]; omega
  · have j := b e
    simp [e]; omega

theorem boundary (i j : Prop) (s h k l : Nat) (a : test «rabbi-yehudah-b-ilai» True i s h) (b : test «rabbi-yehudah-b-ilai» False j k l) :
    k=s+1 ∧ h=l+1 ∧ ¬(i ↔ j) := by
  simp [test] at * <;> grind

end Talmud.DoubleExclusionAllocation
