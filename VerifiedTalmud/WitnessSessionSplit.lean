import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 1:1:10. Rabbi Elazar ben Taddai asks the Sages about separate morning and evening observations. They do not combine them in this seclusion case.
MODEL: Count distinct witnesses per session. Compare a pooled threshold to two observers of one occurrence. Do not transfer this rule to the exceptions for other evidence.
-/
namespace Talmud.WitnessSessionSplit
open Catalog

def test (v : Person) (morning evening : Nat) := v=«rebbi-eleazar-b-thaddeus» ∧ (2≤morning ∨ 2≤evening)

theorem criterion (m e : Nat) :
    2≤m+e ∧ ¬test «rebbi-eleazar-b-thaddeus» m e ↔ m=1 ∧ e=1 := by
  simp [test] at * <;> grind

theorem boundary (m n : Nat) :
    (∀ a b, a+b=m+n → test «rebbi-eleazar-b-thaddeus» a b) ↔ 3≤m+n := by
  constructor
  · intro h
    have q := h (min 1 (m+n)) (m+n-1) (by omega)
    simp [test] at q <;> omega
  · intro h a b k
    simp [test] <;> omega

end Talmud.WitnessSessionSplit
