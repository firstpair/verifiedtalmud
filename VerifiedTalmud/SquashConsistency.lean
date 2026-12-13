import VerifiedTalmud.Catalog

namespace Talmud.SquashConsistency
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 3:4:6.
MODELING: Joshua links the two periods for sanctifying in the hollowed vessel. Compare Yohanan's restrictive resolution without conflating collection of already sanctified water. -/

def linked (p : Person) (early : Prop) (late : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (early → late) ∧ (¬late → ¬early)

def restricted (p : Person) (early : Prop) (late : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬early ∧ ¬late

theorem mixedVerdict (early : Prop) (late : Prop) : early → ¬late → ¬linked «rabbi-yehoshua-b-hananyah» early late ∧ ¬restricted «rabbi-yochanan-b-napacha» early late := by
  unfold linked restricted at *
  grind

theorem strengthOfTheResolution (early : Prop) (late : Prop) : linked «rabbi-yehoshua-b-hananyah» early late → (¬restricted «rabbi-yochanan-b-napacha» early late ↔ late) := by
  unfold linked restricted at *
  grind

end Talmud.SquashConsistency
