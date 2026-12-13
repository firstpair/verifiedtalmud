import VerifiedTalmud.Catalog

namespace Talmud.SevenPeoples
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:8:4.
MODELING: Test the numerical link in Abun's interpretation, under an explicit one-people-per-mention accounting hypothesis. Do not assume the seven occurrences already prove seven distinct referents. -/

def account (p : Person) (mentions : Nat) (duplicates : Nat) (covered : Nat) := p=«rabbi-abun-jerusalem» ∧ mentions=7 ∧ covered+duplicates=mentions

theorem noRoomForRepetition (mentions : Nat) (duplicates : Nat) (covered : Nat) : account «rabbi-abun-jerusalem» mentions duplicates covered → (covered=7 ↔ duplicates=0) := by
  unfold account at *
  grind

theorem concentrationBound (mentions : Nat) (duplicates : Nat) (covered : Nat) : account «rabbi-abun-jerusalem» mentions duplicates covered → covered<duplicates → covered≤3 := by
  unfold account at *
  grind

end Talmud.SevenPeoples
