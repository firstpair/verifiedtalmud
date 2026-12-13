import VerifiedTalmud.Catalog

namespace Talmud.UnripeOil
open Catalog

/- SOURCE: Menachot 86a:3.
MODELING: Yirmeya bar Abba’s oil reading uses growth strictly below one third. Work in arbitrary common units rather than rounding. -/

def unripeOil (p : Person) (grown : Nat) (full : Nat) := p=«rav-yirmeyah-b-abba» ∧ (3*grown<full)

theorem criterion (grown : Nat) (full : Nat) : unripeOil «rav-yirmeyah-b-abba» grown full ∧ ¬unripeOil «rav-yirmeyah-b-abba» (grown+1) full ↔ 3*grown<full ∧ full≤3*grown+3 := by
  unfold unripeOil at *
  grind

theorem consequence (grown : Nat) (full : Nat) : unripeOil «rav-yirmeyah-b-abba» (2*grown) (2*full) ↔ unripeOil «rav-yirmeyah-b-abba» grown full := by
  unfold unripeOil at *
  grind

end Talmud.UnripeOil
