import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 9:4:1. Rabbi Shimon exempts mistaken personal identity even where the prior view would find liability.
MODEL: Restrict to the otherwise qualifying cases and compare intended and actual individuals by identifiers.
-/
namespace Talmud.IndividualIdentityTest
open Catalog

def test (v : Person) (eligible : Prop) (intended actual : Nat) := v=«shimon-bar-yochai» ∧ eligible ∧ intended=actual

theorem criterion (e : Prop) (i a b : Nat) (h : test «shimon-bar-yochai» e i a) :
    ¬test «shimon-bar-yochai» e i b ↔ a≠b := by
  simp [test] at * <;> grind

theorem boundary (e : Prop) (i a b : Nat) (h : a≠b) :
    (test «shimon-bar-yochai» e i a ∨ test «shimon-bar-yochai» e i b) ↔ e ∧ (i=a ∨ i=b) ∧ ¬(i=a ∧ i=b) := by
  simp [test] at * <;> grind

end Talmud.IndividualIdentityTest
