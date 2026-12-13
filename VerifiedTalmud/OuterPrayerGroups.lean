import VerifiedTalmud.Catalog

namespace Talmud.OuterPrayerGroups
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:4:8.
MODELING: Track Hisda's explicit three initial and three final blessings as disjoint groups, allowing a separate middle. The text does not specify a universal length for the middle here. -/

def layout (p : Person) (opening : Nat) (closing : Nat) (middle : Nat) (total : Nat) := p=«rav-chisda» ∧ opening=3 ∧ closing=3 ∧ total=opening+middle+closing

theorem minimumLength (opening : Nat) (closing : Nat) (middle : Nat) (total : Nat) : layout «rav-chisda» opening closing middle total → 6≤total ∧ (total=6 ↔ middle=0) := by
  unfold layout at *
  grind

theorem inferringTheMiddle (opening : Nat) (closing : Nat) (middle : Nat) (total : Nat) : layout «rav-chisda» opening closing middle total → (middle=1 ↔ total=7) := by
  unfold layout at *
  grind

end Talmud.OuterPrayerGroups
