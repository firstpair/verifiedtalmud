import VerifiedTalmud.Catalog
/-! Sukkah 53b:7–10, 54a:6–9. DISPUTE: sounds versus complete
groups of three. MODEL: flags add fixed blocks to the daily schedule.
The per-additional-offering proposal is a hypothesis challenged on
55a. It is never treated as a settled rule. -/
namespace Talmud.TempleBlasts
open Catalog

def groups (extras : Nat) (friday festival : Bool) :=
  7 + 3*extras + (if friday then 2 else 0) + (if festival then 4 else 0)

def countBy (teacher : Person) (n sounds : Nat) :=
  teacher=«rabbi-yehudah-b-ilai» ∧ sounds=3*n

theorem translate (n t : Nat) (h : countBy «rabbi-yehudah-b-ilai» n t) :
    (7≤n ∧ n≤16) ↔ 21≤t ∧ t≤48 := by
  simp [countBy] at h
  omega

theorem baseline (n : Nat) (f w : Bool) :
    countBy «rabbi-yehudah-b-ilai» (groups n f w) 21 ↔ n=0 ∧ f=false ∧ w=false := by
  cases f <;> cases w <;> simp [countBy,groups] <;> omega

theorem maximum (n : Nat) (h : n≤1) (f w : Bool) :
    countBy «rabbi-yehudah-b-ilai» (groups n f w) 48 ↔ n=1 ∧ f=true ∧ w=true := by
  cases f <;> cases w <;> simp [countBy,groups] <;> omega

theorem ceiling (n : Nat) (h : n≤1) (f w : Bool) (t : Nat)
    (H : countBy «rabbi-yehudah-b-ilai» (groups n f w) t) : 21≤t ∧ t≤48 := by
  simp [countBy,groups] at H
  split at H <;> split at H <;> omega

def adjustment (p : Person) (removed : Nat) :=
  (p=«rav-zera» ∧ removed=3) ∨ (p=«rava» ∧ removed>3)

theorem problem :
    countBy «rabbi-yehudah-b-ilai» (groups 2 false true) 51 ∧ countBy «rabbi-yehudah-b-ilai» (groups 3 false false) 48 := by
  simp [countBy,groups]

theorem rival (r : Nat) :
    (adjustment «rav-zera» r ↔ 51-r=48) ∧ (adjustment «rava» r ↔ 51-r<48) := by
  simp +decide [adjustment]
  omega

theorem twoRoutes :
    groups 1 true true = groups 3 false false ∧
      countBy «rabbi-yehudah-b-ilai» (groups 1 true true) 48 := by
  simp [countBy,groups]

end Talmud.TempleBlasts
