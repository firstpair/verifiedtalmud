import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 16b:17-18. Rabbi Shimon counts four modes in all and three for each group, with different exclusive modes.
MODEL: Treat the counts as cardinalities of a two-set partition of the listed modes. No classification beyond the baraita.
-/
namespace Talmud.SeveranceModes
open Catalog

def test (v : Person) (common left right : Nat) := v=«shimon-bar-yochai» ∧ common+left=3 ∧ common+right=3 ∧ common+left+right=4

theorem intersection (c a b : Nat) :
    test «shimon-bar-yochai» c a b ↔ c=2 ∧ a=1 ∧ b=1 := by
  simp [test] at * <;> omega

theorem access (c a b : Nat) (h : test «shimon-bar-yochai» c a b) (x y : Nat) (p : x≤a) (q : y≤b) :
    c+x+y=4 ↔ x=1 ∧ y=1 := by
  simp [test] at * <;> omega

end Talmud.SeveranceModes
