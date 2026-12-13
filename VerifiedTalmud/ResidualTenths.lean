import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 68a:19. Judah the Patriarch answers the ten daughters objection by successive tenths, before equal redistribution.
MODEL: Scale an estate by 10^n to avoid rounding. Each step takes one unit out of ten and leaves nine.
-/
namespace Talmud.ResidualTenths
open Catalog

def residue (v : Person) (unit : Nat) : Nat → Nat
  | 0 => unit
  | n+1 => if v = «rabi» then 9 * residue v unit n else 0

def pool (unit : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => unit * 10^n + 9 * pool unit n

theorem conserves (u n : Nat) : residue «rabi» u n + pool u n = u * 10^n := by
  induction n with
  | zero => simp [residue, pool]
  | succ n ih =>
    simp only [residue, ite_true, pool, Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem survives (u n : Nat) (h : u > 0) : 0 < residue «rabi» u n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [residue, ite_true]
    omega

theorem ten (u : Nat) : residue «rabi» u 10 = 3486784401 * u := by
  simp [residue]
  omega

end Talmud.ResidualTenths
