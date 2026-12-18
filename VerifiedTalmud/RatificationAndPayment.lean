import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RatificationAndPayment
open Catalog

/- SOURCE: Bava Metzia 16b:15–16.
MODELING: Distinguish the two reasons in Rabbi Yohanan's found-note rule. Grant ratification removes the concern about nonissuance for this analysis. Repaid denotes concern about prior payment. -/

def initial (ratified : Prop) (neverLoan : Prop) := ¬ratified ∧ neverLoan

def barred (p : Person) (ratified : Prop) (neverLoan : Prop) (repaid : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((¬ratified ∧ neverLoan) ∨ repaid)

def attribution15 : List String := ["א\"ר", "אבהו", "א\"ר", "יוחנן", "המוצא", "שטר", "חוב", "בשוק", "אע\"פ", "שכתוב", "בו", "הנפק", "לא", "יחזירו", "לבעלים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution15.drop 0).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem whatCertificationCannotDo (ratified : Prop) (neverLoan : Prop) (repaid : Prop) : (participant «rabbi-abahu» = true) ∧
    (ratified → ((barred «rabbi-yochanan-b-napacha» ratified neverLoan repaid ↔ repaid) ∧ ¬initial ratified neverLoan)) := by
  refine ⟨by decide, ?_⟩
  unfold initial barred at *
  grind

theorem whenCertificationChangesOutcome (neverLoan : Prop) (repaid : Prop) : (participant «rabbi-abahu» = true) ∧
    (barred «rabbi-yochanan-b-napacha» False neverLoan repaid ∧ ¬barred «rabbi-yochanan-b-napacha» True neverLoan repaid ↔ neverLoan ∧ ¬repaid) := by
  refine ⟨by decide, ?_⟩
  unfold barred at *
  grind

end Talmud.RatificationAndPayment
