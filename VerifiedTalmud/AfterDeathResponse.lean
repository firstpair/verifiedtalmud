import VerifiedTalmud.Catalog

namespace Talmud.AfterDeathResponse
open Catalog

/- SOURCE: Berakhot 19a:2–4.
MODELING: Compare the two stone readings against Rav Pappa’s incident. In a two-explanation model allow an independent defense of scholarly honor. -/

def stone (knows : Prop) (cares : Prop) := ¬knows ∨ (knows ∧ ¬cares)

def event (p : Person) (knows : Prop) (cares : Prop) (defended : Prop) := p=«rav-pappa» ∧ ((knows ∧ cares) ∨ defended)

theorem independentGround (knows : Prop) (cares : Prop) (defended : Prop) : stone knows cares → (event «rav-pappa» knows cares defended ↔ defended) := by
  unfold stone event at *
  grind

theorem epistemicAmbiguity  : event «rav-pappa» False False True ∧ event «rav-pappa» True False True := by
  unfold event at *
  grind

end Talmud.AfterDeathResponse
