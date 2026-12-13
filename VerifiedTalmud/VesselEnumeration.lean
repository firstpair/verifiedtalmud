import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 106a:13-14. Rabbi requires one vessel for each possible number of tenths while the Sages use the maximum.
MODEL: Extend the enumeration to an arbitrary cap. Quantities are tenths of an ephah, and the five kinds contribute separately.
-/
namespace Talmud.VesselEnumeration
open Catalog

def total (v : Option Person) : Nat → Nat
  | 0 => 0
  | n+1 => total v n + (if v=some «rabi» then n+1 else 1)

theorem triangular (n : Nat) :
    2*total (some «rabi») n=n*(n+1) := by
  induction n with
    | zero => rfl
    | succ n ih => rw [total, Nat.succ_mul n (n+1+1), Nat.mul_succ n (n+1)]; simp; omega

theorem linear (n : Nat) :
    total none n=n := by
  induction n with
    | zero => rfl
    | succ n ih => simp [total,ih]

theorem reported :
    total (some «rabi») 60=1830 ∧ 5*total (some «rabi») 60=9150 ∧ 5*total none 60=300 := by
  have h := triangular 60; rw [linear]; omega

end Talmud.VesselEnumeration
