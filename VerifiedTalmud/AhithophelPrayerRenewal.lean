import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 4:4:2. Ahithophel is reported to have composed three new prayers daily in a discussion of avoiding rote recitation.
MODEL: Count newly formulated prayers over whole days at the reported constant rate. Compare with a hypothetical one-per-day benchmark for renewal, without equating a new prayer with a required innovation.
-/
namespace Talmud.AhithophelPrayerRenewal
open Catalog

def test (v : Person) (d t : Nat) := v=«achitofel» ∧ (t=3*d)

theorem criterion (d t : Nat) (h : test «achitofel» d t) :
    t-d=2*d ∧ (d<t ↔ d>0) := by
  simp [test] at * <;> omega

theorem boundary (d t e u : Nat) (h : test «achitofel» d t) (q : test «achitofel» e u) (r : t≤u) :
    test «achitofel» (e-d) (u-t) ∧ d≤e := by
  simp [test] at * <;> omega

end Talmud.AhithophelPrayerRenewal
