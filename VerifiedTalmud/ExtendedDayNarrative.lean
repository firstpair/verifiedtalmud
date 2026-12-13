import VerifiedTalmud.Catalog

namespace Talmud.ExtendedDayNarrative
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:3:6.
MODELING: Use only the narrated order in Rabbi's eulogy, with strict ticks for successive tasks. The Hebrew begins Nathan, the English Nahman. No narrator identification assumed. -/

def account (p : Person) (home : Nat) (water : Nat) (light : Nat) (sunset : Nat) (call : Nat) := p=rabi ∧ home<water ∧ water<light ∧ light≤sunset ∧ call=sunset

theorem dawnSignal (home : Nat) (water : Nat) (light : Nat) (sunset : Nat) (call : Nat) : account rabi home water light sunset call → home+2≤call ∧ light≤call := by
  unfold account at *
  grind

theorem minimalInterval (home : Nat) (water : Nat) (light : Nat) (sunset : Nat) (call : Nat) : account rabi home water light sunset call → call=home+2 → water=home+1 ∧ light=sunset := by
  unfold account at *
  grind

end Talmud.ExtendedDayNarrative
