import VerifiedTalmud.Catalog

namespace Talmud.MaternalRedemption
open Catalog

/- SOURCE: Bekhorot 47a:12–15.
MODELING: Compare the grounds offered by Rav Pappa and the report in Rava's name for the firstborn exemption. Use distinct paternal cases. A lineage flaw on one view does not eliminate the maternal status in Rav Pappa's case. The implications give sufficient cases only. -/

def pappa (p : Person) (gentileFather : Prop) (leviteMother : Prop) (exempt : Prop) := p=«rav-pappa» ∧ (gentileFather ∧ leviteMother → exempt)

def womb (p : Person) (israeliteFather : Prop) (leviteMother : Prop) (exempt : Prop) := p=rava ∧ (israeliteFather ∧ leviteMother → exempt)

def limited (gentileFather : Prop) (leviteMother : Prop) (flawed : Prop) (exempt : Prop) := gentileFather ∧ leviteMother ∧ ¬flawed → exempt

theorem effectOfAFlaw (gentileFather : Prop) (leviteMother : Prop) (flawed : Prop) (exempt : Prop) : limited gentileFather leviteMother flawed exempt ∧ ¬pappa «rav-pappa» gentileFather leviteMother exempt ↔ gentileFather ∧ leviteMother ∧ flawed ∧ ¬exempt := by
  unfold pappa limited at *
  grind

theorem additionalExplanation (gentileFather : Prop) (israeliteFather : Prop) (leviteMother : Prop) (exempt : Prop) : ¬(gentileFather ∧ israeliteFather) → (pappa «rav-pappa» gentileFather leviteMother exempt ∧ ¬womb rava israeliteFather leviteMother exempt ↔ israeliteFather ∧ leviteMother ∧ ¬exempt) := by
  unfold pappa womb at *
  grind

end Talmud.MaternalRedemption
