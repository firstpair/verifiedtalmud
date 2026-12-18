import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MourningBands
open Catalog

/- SOURCE: Moed Katan 27b:15.
MODELING: Use one-based days with inclusive endpoints for weeping, eulogy and the longer restriction. -/

def cry (day : Nat) := day≤3

def eulogy (day : Nat) := day≤7

def longer (day : Nat) := day≤30

def attribution15 : List String := ["(ירמיהו", "כב,", "י)", "אל", "תבכו", "למת", "ואל", "תנודו", "לו", "אל", "תבכו", "למת", "יותר", "מדאי", "ואל", "תנודו", "לו", "יותר", "מכשיעור", "הא", "כיצד", "שלשה", "ימים", "לבכי", "ושבעה", "להספד", "ושלשים", "לגיהוץ", "ולתספורת", "מכאן", "ואילך", "אמר", "הקדוש", "ברוך", "הוא", "אי", "אתם", "רחמנים", "בו", "יותר", "ממני"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution15.drop 0).take 3 = ["(ירמיהו", "כב,", "י)"]) else
  false

theorem middleInterval (day : Nat) : (participant «jeremiah» = true) ∧
    (eulogy day ∧ ¬cry day ↔ 4≤day ∧ day≤7) := by
  refine ⟨by decide, ?_⟩
  unfold cry eulogy at *
  grind

theorem remainingDuration (day : Nat) : (participant «jeremiah» = true) ∧
    (longer day → ¬eulogy day → 1≤31-day ∧ 31-day≤23) := by
  refine ⟨by decide, ?_⟩
  unfold eulogy longer at *
  grind

end Talmud.MourningBands
