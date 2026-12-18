import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OtherOil
open Catalog

/- SOURCE: Menachot 11a:19–22.
MODELING: Use the sinner’s offering to test a proposed exclusion of both external sources. Assume the only sources are its own or external oil. No identity inferred from the spelling of the respondent. -/

def sources (own : Prop) (foreignOil : Prop) (disqualified : Prop) := disqualified → own ∨ foreignOil

def exclusion (foreignOil : Prop) (disqualified : Prop) := foreignOil → ¬disqualified

def caseData (own : Prop) (disqualified : Prop) := ¬own ∧ disqualified

def attribution20 : List String := ["וכי", "תימא", "שמן", "דחולין", "ושמן", "דחבירתה", "לא", "פסל", "מתקיף", "לה", "רב", "זוטרא", "בר", "טוביה", "אלא", "מעתה", "מנחת", "חוטא", "דפסל", "בה", "שמן", "היכי", "משכחת", "לה"]

def participant (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((attribution20.drop 8).take 6 = ["מתקיף", "לה", "רב", "זוטרא", "בר", "טוביה"]) else
  false

theorem externalSourceRequired (own : Prop) (foreignOil : Prop) (disqualified : Prop) : (participant «rav-zutra-b-tuviah» = true) ∧
    (sources own foreignOil disqualified → caseData own disqualified → foreignOil ∧ ¬exclusion foreignOil disqualified) := by
  refine ⟨by decide, ?_⟩
  unfold sources exclusion caseData at *
  grind

theorem limitOfCounterexample (own : Prop) (disqualified : Prop) : (participant «rav-zutra-b-tuviah» = true) ∧
    (own → disqualified → sources own False disqualified ∧ exclusion False disqualified) := by
  refine ⟨by decide, ?_⟩
  unfold sources exclusion at *
  grind

end Talmud.OtherOil
