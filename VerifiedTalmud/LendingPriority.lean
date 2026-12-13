import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 71a:3. Rav Yosef orders poor relatives before local poor and local poor before those of another town.
MODEL: Use a sequential allocation with equal one-unit loans, disjoint tiers, and no other considerations.
-/
namespace Talmud.LendingPriority
open Catalog

def test (v : Person) (funds family townsfolk : Nat) := if v=«rav-yosef-b-chiyya» then funds-family-townsfolk else 0

theorem spill (f a b : Nat) :
    0<test «rav-yosef-b-chiyya» f a b ↔ a+b<f := by
  simp [test] at * <;> omega

theorem increase (f a b k : Nat) :
    test «rav-yosef-b-chiyya» (f+k) a b-test «rav-yosef-b-chiyya» f a b=k ↔ k=0 ∨ a+b≤f := by
  simp [test] at * <;> omega

end Talmud.LendingPriority
