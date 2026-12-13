import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 119a:9-12. Yehuda reads rest then inheritance as Shiloh then Jerusalem. Shimon reverses the identifications and the reply invokes even the earlier destination.
MODEL: Test the two-place exchange only. Use the times when the destinations are first reached, with Shiloh earlier.
-/
namespace Talmud.RestInheritanceOrder
open Catalog

def test (v : Person) (shiloh jerusalem rest inheritance : Nat) := v=«rabbi-yehudah-b-ilai» ∧ rest=shiloh ∧ inheritance=jerusalem ∨ v=«shimon-bar-yochai» ∧ rest=jerusalem ∧ inheritance=shiloh

theorem criterion (s j r i : Nat) (_t : s<j) (_h : test «rabbi-yehudah-b-ilai» s j r i ∨ test «shimon-bar-yochai» s j r i) :
    (r<i ↔ test «rabbi-yehudah-b-ilai» s j r i) ∧ (i<r ↔ test «shimon-bar-yochai» s j r i) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s j r i : Nat) (_t : s<j) (_h : test «shimon-bar-yochai» s j r i) (d : Nat) :
    d<r ∧ ¬d<i ↔ s≤d ∧ d<j := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.RestInheritanceOrder
