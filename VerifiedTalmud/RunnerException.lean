import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 3:7:2. Yose the Babylonian, explicitly identified here with Yose the Small, distinguishes late Friday from ordinary running.
MODEL: Aggregate assessed amounts for otherwise comparable cases, isolating the time exception.
-/
namespace Talmud.RunnerException
open Catalog

def amount (v : Person) (total friday : Nat) :=
  if v=«rabbi-yosei-the-small» then total-friday else total

theorem exact (t f : Nat) (h : f≤t) :
    t-amount «rabbi-yosei-the-small» t f=f := by
  simp [amount]; omega

theorem reclassify (t f k : Nat) (h : f+k≤t) :
    amount «rabbi-yosei-the-small» t f =
    amount «rabbi-yosei-the-small» t (f+k) + k := by
  simp [amount]; omega

end Talmud.RunnerException
