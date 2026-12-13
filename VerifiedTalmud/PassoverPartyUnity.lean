import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:13:3. Rabbi Shimon distinguishes a group moving together from a group divided between inside and outside.
MODEL: Read the supplied clause permitting eaters two locations successively with the explicit ban on simultaneous division. Record inside and outside counts in a single sitting.
-/
namespace Talmud.PassoverPartyUnity
open Catalog

def test (v : Person) (i o n : Nat) := v=«shimon-bar-yochai» ∧ (i+o=n ∧ ¬(0<i ∧ 0<o))

theorem criterion (i o n : Nat) :
    test «shimon-bar-yochai» i o n ↔ i=n ∧ o=0 ∨ o=n ∧ i=0 := by
  simp [test] at * <;> grind

theorem boundary (i j n : Nat) (h : test «shimon-bar-yochai» i (n-i) n) (q : test «shimon-bar-yochai» j (n-j) n) (k : i<j) :
    i=0 ∧ j=n := by
  simp [test] at * <;> grind

end Talmud.PassoverPartyUnity
