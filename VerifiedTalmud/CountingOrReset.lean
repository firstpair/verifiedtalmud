import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CountingOrReset
open Catalog

/- SOURCE: Niddah 37b:6–7.
MODELING: Contrast noncredit under Abaye's citation with the reset attributed to Eliezer in Rava's reply. Assume otherwise countable days, with fewer than seven accrued. Compare remaining credit required. -/

def pause (p : Person) (accrued : Nat) (remaining : Nat) := p=abaye ∧ remaining+accrued=7

def reset (p : Person) (remaining : Nat) := p=Person.eliezer ∧ remaining=7

def attribution7 : List String := ["ורבא", "הא", "מני", "רבי", "אליעזר", "היא", "דאמר", "מסתר", "נמי", "סתרה"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution7.drop 0).take 1 = ["ורבא"]) else
  false

theorem practicalDelay (accrued : Nat) (period : Nat) (remaining : Nat) : (participant «rava» = true) ∧
    (accrued<7 → accrued+period≥7 → pause abaye accrued remaining → 0<remaining ∧ remaining≤period) := by
  refine ⟨by decide, ?_⟩
  unfold pause at *
  grind

theorem extraCostOfReset (accrued : Nat) (remaining : Nat) : (participant «rava» = true) ∧
    (pause abaye accrued remaining → ∀ n : Nat, reset Person.eliezer n → n-remaining=accrued) := by
  refine ⟨by decide, ?_⟩
  unfold pause reset at *
  grind

end Talmud.CountingOrReset
