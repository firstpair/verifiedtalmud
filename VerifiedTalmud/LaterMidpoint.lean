import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 26b:13. Judah identifies the midpoint as that of the last minḥa. The two starts appear in :12.
MODEL: Twelve seasonal hours. Each hour is four times a positive number of ticks, measured from sunrise.
-/
namespace Talmud.LaterMidpoint
open Catalog

def midpoint (v : Person) (t q : Nat) :=
  if v=«rabbi-yehudah-b-ilai» then 2*t=38*q+48*q else 2*t=26*q+48*q

theorem uniqueTime (t q : Nat) :
    midpoint «rabbi-yehudah-b-ilai» t q ↔ t=43*q := by
  simp [midpoint]; omega

theorem shift (early late q : Nat) (p : q>0)
    (h : midpoint «rabbi-yehudah-b-ilai» late q) (f : 2*early=26*q+48*q) :
    early < late ∧ late-early=6*q ∧ 48*q-late=5*q := by
  simp [midpoint] at h; omega

end Talmud.LaterMidpoint
