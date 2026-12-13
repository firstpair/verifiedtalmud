import VerifiedTalmud.Catalog

namespace Talmud.PairedRiteCounts
open Catalog

/- SOURCE: Zevachim 107b:5–9.
MODELING: Compare two accounts of Rabbi Akiva on outside service in one lapse. The pairs are slaughter with sprinkling and sprinkling with offering up respectively. Keep Abaye's interpretation separate from Rabbi Abbahu's and use the stated common total for all three. -/

def abbahu (p : Person) (firstPair : Nat) (secondPair : Nat) (triple : Nat) := p=«rabbi-abahu» ∧ firstPair=2 ∧ secondPair=1 ∧ triple=2

def alternative (p : Person) (firstPair : Nat) (secondPair : Nat) (triple : Nat) := p=abaye ∧ firstPair=1 ∧ secondPair=2 ∧ triple=2

theorem invariantSum (firstPair : Nat) (secondPair : Nat) (triple : Nat) : (abbahu «rabbi-abahu» firstPair secondPair triple ∨ alternative abaye firstPair secondPair triple) → firstPair+secondPair=triple+1 := by
  unfold abbahu alternative at *
  grind

theorem whichAdditionMatters (firstPair : Nat) (secondPair : Nat) (triple : Nat) : (abbahu «rabbi-abahu» firstPair secondPair triple ∨ alternative abaye firstPair secondPair triple) → (firstPair<triple ↔ secondPair=triple) := by
  unfold abbahu alternative at *
  grind

end Talmud.PairedRiteCounts
