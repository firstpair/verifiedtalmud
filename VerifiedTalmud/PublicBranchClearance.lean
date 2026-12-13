import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 27b:16. Rabbi Yehuda uses loaded-camel clearance while Rabbi Shimon clears the full projection.
MODEL: Assume passage for either load requires clearance for both. The flag denotes complete removal of overhang, otherwise h is remaining clearance and x and y the two load heights.
-/
namespace Talmud.PublicBranchClearance
open Catalog

def test (v : Person) (b : Prop) (h x y : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (b ∨ x≤h ∧ y≤h) ∨ v=«shimon-bar-yochai» ∧ b

theorem criterion (b : Prop) (h x y : Nat) :
    test «rabbi-yehudah-b-ilai» b h x y ∧ ¬test «shimon-bar-yochai» b h x y ↔ ¬b ∧ max x y≤h := by
  by_cases s : b <;> simp [test,s,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] <;> omega

theorem boundary (h x y k : Nat) (q : test «rabbi-yehudah-b-ilai» False h x y) :
    test «rabbi-yehudah-b-ilai» False (h-k) x y ↔ (x=0 ∨ k≤h-x) ∧ (y=0 ∨ k≤h-y) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> omega

end Talmud.PublicBranchClearance
