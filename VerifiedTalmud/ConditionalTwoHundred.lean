import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ConditionalTwoHundred
open Catalog

/- SOURCE: Gittin 74b:18.
MODELING: Rava infers a consent test from Hillel's ordinance. Assume an exact payment condition and treat multiple installments as one tender, without deciding excess payment. -/

def passes (p : Person) (amount : Nat) (consent : Prop) := p=rava ∧ amount=200 ∧ consent

def attribution18 : List String := ["ואמר", "רבא", "מתקנתו", "של", "הלל", "נשמע", "הרי", "זה", "גיטך", "על", "מנת", "שתתני", "לי", "מאתים", "זוז", "ונתנה", "לו", "מדעתו", "מגורשת", "על", "כורחו", "אינה", "מגורשת"]

def participant (p : Person) : Bool :=
  if p = «hillel» then decide ((attribution18.drop 4).take 1 = ["הלל"]) else
  false

theorem makingUpAShortfall (amount : Nat) (extra : Nat) (consent : Prop) : (participant «hillel» = true) ∧
    (consent → amount<200 → (passes rava (amount+extra) consent ↔ extra=200-amount)) := by
  refine ⟨by decide, ?_⟩
  unfold passes at *
  grind

theorem amountCannotCureRefusal (consent : Prop) : (participant «hillel» = true) ∧
    ((∀ n, ¬passes rava n consent) ↔ ¬consent) := by
  refine ⟨by decide, ?_⟩
  unfold passes
  constructor
  · intro h; specialize h 200; grind
  · grind

end Talmud.ConditionalTwoHundred
