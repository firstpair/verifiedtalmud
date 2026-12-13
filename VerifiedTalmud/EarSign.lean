import VerifiedTalmud.Catalog

namespace Talmud.EarSign
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 8:3:6.
MODELING: Jonah’s two sign descriptions as reported only. Assume one of the two described ear classes and the two parental alternatives. No biological validation. -/

def reading (p : Person) (small : Prop) (mare : Prop) (donkeySire : Prop) := p=«rabbi-yonah» ∧ (small → mare ∧ donkeySire) ∧ (¬small → ¬mare ∧ ¬donkeySire)

theorem parentsCohere (small : Prop) (mare : Prop) (donkeySire : Prop) : reading «rabbi-yonah» small mare donkeySire → (mare ↔ donkeySire) := by
  unfold reading at *
  grind

theorem selectionEquivalence (small : Prop) (mare : Prop) (donkeySire : Prop) : reading «rabbi-yonah» small mare donkeySire → (small ↔ mare ∧ donkeySire) := by
  unfold reading at *
  grind

end Talmud.EarSign
