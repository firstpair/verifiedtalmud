import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 5:3:8. Judah bar Pazi restricts the quoted arrangement to a normal same-day return.
MODEL: Use customary durations, allowing time for business at destination.
-/
namespace Talmud.RoundTripTrade
open Catalog

def within (v : Person) (outward work back day : Nat) :=
  v=«rabbi-yehudah-b-pazi» ∧ outward+work+back≤day

theorem symmetric (d w t : Nat) :
    within «rabbi-yehudah-b-pazi» t w t d ↔ w≤d ∧ t≤(d-w)/2 := by
  simp [within]; omega

theorem margin (a b w d k : Nat) (h : within «rabbi-yehudah-b-pazi» a w b d) :
    within «rabbi-yehudah-b-pazi» (a+k) w b d ↔ k≤d-(a+w+b) := by
  simp [within] at *; omega

end Talmud.RoundTripTrade
