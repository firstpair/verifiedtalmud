import VerifiedTalmud.Catalog

namespace Talmud.OtherOil
open Catalog

/- SOURCE: Menachot 11a:19–22.
MODELING: Use the sinner’s offering to test a proposed exclusion of both external sources. Assume the only sources are its own or external oil. No identity inferred from the spelling of the respondent. -/

def sources (own : Prop) (foreignOil : Prop) (disqualified : Prop) := disqualified → own ∨ foreignOil

def exclusion (foreignOil : Prop) (disqualified : Prop) := foreignOil → ¬disqualified

def caseData (own : Prop) (disqualified : Prop) := ¬own ∧ disqualified

theorem externalSourceRequired (own : Prop) (foreignOil : Prop) (disqualified : Prop) : sources own foreignOil disqualified → caseData own disqualified → foreignOil ∧ ¬exclusion foreignOil disqualified := by
  unfold sources exclusion caseData at *
  grind

theorem limitOfCounterexample (own : Prop) (disqualified : Prop) : own → disqualified → sources own False disqualified ∧ exclusion False disqualified := by
  unfold sources exclusion at *
  grind

end Talmud.OtherOil
