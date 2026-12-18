import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AggregationAndMeasure
open Catalog

/- SOURCE: Sotah 9a:5–6.
MODELING: Distinguish combining the acts into one account from preserving their measure. Use additive positive units as an illustrative reading of the two functions. -/

def account (first : Nat) (second : Nat) (combined : Nat) := combined=first+second

def measure (combined : Nat) (assessment : Nat) := assessment=combined

def attribution5 : List String := ["ומאחר", "דנפקא", "ליה", "מאחת", "לאחת", "למצא", "חשבון", "(ישעיהו", "ט,", "ד)", "כי", "כל", "סאון", "סואן", "ברעש", "למה", "לי", "לכמדה"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution5.drop 7).take 1 = ["(ישעיהו"]) else
  false

theorem noDiscountFollows (first : Nat) (second : Nat) (combined : Nat) (assessment : Nat) : (participant «isaiah» = true) ∧
    (account first second combined → measure combined assessment → 0<first → 0<second → first<assessment ∧ second<assessment) := by
  refine ⟨by decide, ?_⟩
  unfold account measure at *
  grind

theorem recoveringTheUnobservedShare (first : Nat) (second : Nat) (combined : Nat) (assessment : Nat) : (participant «isaiah» = true) ∧
    (account first second combined → measure combined assessment → second=assessment-first ∧ (assessment=first ↔ second=0)) := by
  refine ⟨by decide, ?_⟩
  unfold account measure at *
  grind

end Talmud.AggregationAndMeasure
