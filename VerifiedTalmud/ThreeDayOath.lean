import VerifiedTalmud.Catalog

namespace Talmud.ThreeDayOath
open Catalog

/- SOURCE: Shevuot 25a:15–16.
MODELING: Compare only the explicitly three-day case reported by Yohanan and the unspecified declaration of the Mishnah. Immediate marks release to sleep at once. Ordinary marks an effective ordinary oath, incompatible here with immediate release. -/

def specific (p : Person) (three : Prop) (immediate : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (three → immediate)

def general (three : Prop) (immediate : Prop) (ordinary : Prop) := (¬three → ordinary) ∧ ¬(ordinary ∧ immediate)

theorem reconstructingTheWording (three : Prop) (immediate : Prop) (ordinary : Prop) : specific «rabbi-yochanan-b-napacha» three immediate → general three immediate ordinary → (immediate ↔ three) ∧ (ordinary ↔ ¬three) := by
  unfold specific general at *
  grind

theorem overgeneralization (three : Prop) (immediate : Prop) (ordinary : Prop) : ordinary → general three immediate ordinary → (specific «rabbi-yochanan-b-napacha» three immediate ↔ ¬three) := by
  unfold specific general at *
  grind

end Talmud.ThreeDayOath
