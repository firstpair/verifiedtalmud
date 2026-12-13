import VerifiedTalmud.Catalog

namespace Talmud.MakersWorship
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:7:3.
MODELING: Zeira objects to applying the likeness to worshippers of celestial bodies and reads makers instead. Mana answers the hypothetical by their future shame. Test the objection under both assumptions. -/

def objection (p : Person) (worshippers : Prop) (celestial : Prop) (shame : Prop) := p=«rav-zera» ∧ (worshippers ∧ celestial ∧ ¬shame)

theorem criterion (worshippers : Prop) (celestial : Prop) (shame : Prop) : objection «rav-zera» worshippers celestial shame ∧ ¬objection «rav-zera» False celestial shame ↔ worshippers ∧ celestial ∧ ¬shame := by
  unfold objection at *
  grind

theorem consequence (worshippers : Prop) (celestial : Prop) (shame : Prop) (h : celestial) : ¬objection «rav-zera» worshippers celestial shame ↔ ¬worshippers ∨ shame := by
  unfold objection at *
  grind

end Talmud.MakersWorship
