import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SuspiciousLoanCases
open Catalog

/- SOURCE: Sanhedrin 32b:2–4.
MODELING: Compare the two explanations of the requirement of inquiry in the admission or loan domain only. Pappa subdivides this domain by suspected deception, in accord with Resh Lakish's textual distinction. -/

def ordinary (p : Person) (loan : Prop) := p=rava ∧ loan

def unexamined (p : Person) (loan : Prop) (suspicious : Prop) := p=«rav-pappa» ∧ loan ∧ ¬suspicious

def attribution4 : List String := ["כדריש", "לקיש", "דריש", "לקיש", "רמי", "כתיב", "(ויקרא", "יט,", "טו)", "בצדק", "תשפוט", "עמיתך", "וכתיב", "(דברים", "טז,", "כא)", "צדק", "צדק", "תרדף", "הא", "כיצד", "כאן", "בדין", "מרומה", "כאן", "בדין", "שאין", "מרומה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution4.drop 0).take 2 = ["כדריש", "לקיש"]) else
  false

theorem distinguishingClaim (loan : Prop) (suspicious : Prop) : (participant «rabbi-shimon-b-lakish» = true) ∧
    (ordinary rava loan ∧ ¬unexamined «rav-pappa» loan suspicious ↔ loan ∧ suspicious) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary unexamined at *
  grind

theorem roleOfSuspicion (loan : Prop) : (participant «rabbi-shimon-b-lakish» = true) ∧
    (¬(unexamined «rav-pappa» loan True ↔ unexamined «rav-pappa» loan False) ↔ ordinary rava loan) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary unexamined at *
  grind

end Talmud.SuspiciousLoanCases
