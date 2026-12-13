import VerifiedTalmud.Catalog

namespace Talmud.UnbornEligibility
open Catalog

/- SOURCE: Yevamot 67a:7.
MODELING: Compare the two reasons ascribed to Yose in the stated priestly household. Isolate the impediment due to the unborn heir. Apply maternal status only in utero and hold all other bars absent. -/

def maternal (p : Person) (priestess : Prop) (born : Prop) := p=«rabbah-b-nachmani» ∧ (born ∨ priestess)

def birthGate (p : Person) (born : Prop) := p=«rav-yosef-b-chiyya» ∧ born

theorem preciseTestCase (priestess : Prop) (born : Prop) : ¬(maternal «rabbah-b-nachmani» priestess born ↔ birthGate «rav-yosef-b-chiyya» born) ↔ priestess ∧ ¬born := by
  unfold maternal birthGate at *
  grind

theorem effectOfBirthOnBothAccounts (priestess : Prop) : ((¬maternal «rabbah-b-nachmani» priestess False ∧ maternal «rabbah-b-nachmani» priestess True) ∧ (¬birthGate «rav-yosef-b-chiyya» False ∧ birthGate «rav-yosef-b-chiyya» True)) ↔ ¬priestess := by
  unfold maternal birthGate at *
  grind

end Talmud.UnbornEligibility
