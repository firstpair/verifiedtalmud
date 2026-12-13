import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 61a:4. Judah counts Jubilee in the ensuing cycle. The Rabbis start the following year. The discussion distinguishes exceptional and ordinary cycles.
MODEL: Index years consecutively. Start at the common first Jubilee, then add seven weeks with or without the extra year. Compare ordinary first-six sowing slots only.
-/
namespace Talmud.JubileeOverlap
open Catalog

def next (v : Person) (jubilee : Nat) :=
  if v = «rabbi-yehudah-b-ilai» then jubilee else jubilee+1

def jubileeAt (v : Person) (first : Nat) : Nat → Nat
  | 0 => first
  | n+1 => next v (jubileeAt v first n) + 49

theorem drift (j n : Nat) :
    jubileeAt «rabbi-yehudah-b-ilai» j n + n = j + 50*n := by
  induction n with
  | zero => simp [jubileeAt]
  | succ n ih =>
    simp [jubileeAt,next]
    omega

theorem sowWindow (j : Nat) :
    (next «rabbi-yehudah-b-ilai» j + 6) - (j+1) = 5 ∧
    (j+1+6) - (j+1) = 6 := by
  simp [next]

theorem shift (j s : Nat) (h : j ≤ s) (k : s ≤ j+1) :
    (s+6) - (j+1) < 6 ↔ s = next «rabbi-yehudah-b-ilai» j := by
  simp [next]
  omega

end Talmud.JubileeOverlap
