import VerifiedTalmud.Catalog

namespace Talmud.SeaInterval
open Catalog

/- SOURCE: Berakhot 59b:2.
MODELING: Interpret the thirty-day interval transmitted by Rami bar Abba for Judah’s blessing as a minimum elapsed time. Assume no intermediate sightings unless expressly counted. -/

def interval (reporter : Person) (prior now : Nat) :=
  reporter=«rami-b-abba» ∧ prior+30≤now

theorem two (a b c : Nat) (h : interval «rami-b-abba» a b) (k : interval «rami-b-abba» b c) : a+60≤c := by
  unfold interval at *; omega

theorem middle (a c : Nat) : (∃ b, interval «rami-b-abba» a b ∧ interval «rami-b-abba» b c) ↔ a+60≤c := by
  constructor
  · rintro ⟨b,h,k⟩; exact two a b c h k
  · intro h; exact ⟨a+30, by unfold interval; grind⟩

end Talmud.SeaInterval
