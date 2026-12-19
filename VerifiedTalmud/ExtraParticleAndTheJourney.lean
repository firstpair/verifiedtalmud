import VerifiedTalmud.Catalog
/-! 18a:8–9. Model the two allocations of the verses. The tanna assigning no added force to “if” needs the separate text for the remaining status rules. The other tanna already derives status from the expanded phrase. The journey verse can address bringing it despite being at pasture or, in a variant, at the threshing place. -/
namespace Talmud.ExtraParticleAndTheJourney
open Catalog

def paragraph8 : List String := ["ותיפוק", "לי", "כולהו", "מהאי", "קרא", "אם", "לא", "משמע", "ליה"]
def paragraph9 : List String := ["ולהאי", "תנא", "דנפקא", "ליה", "מזכר", "אם", "נקבה", "תשא", "ובאת", "מה", "עביד", "להו", "אפילו", "ממירעייהו", "ל\"א", "ממורגייהו"]

def words : List String := paragraph8 ++ paragraph9
def context18ap7 : List String := ["ולהאי", "תנא", "דקא", "יליף", "מהני", "קראי", "תיפוק", "לי", "(ויקרא", "ג,", "א)", "מזכר", "ונקבה", "ההוא", "מיבעי", "ליה", "לולד", "בעלי", "מומין", "ולתמורת", "בעלי", "מומין"]
inductive Use where
  | offeringStatus | timelyJourney
  deriving DecidableEq
def travelVerse (readsIf : Bool) :=
  if readsIf then Use.timelyJourney else Use.offeringStatus

theorem textualCase (readsIf : Bool) :
    ((words.drop 0).take 9 = ["ותיפוק", "לי", "כולהו", "מהאי", "קרא", "אם", "לא", "משמע", "ליה"]) ∧
    ((context18ap7.drop 13).take 9 = ["ההוא", "מיבעי", "ליה", "לולד", "בעלי", "מומין", "ולתמורת", "בעלי", "מומין"] ∧ (travelVerse readsIf = .offeringStatus ↔ readsIf = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases readsIf <;> decide

theorem consequence  :
    ((words.drop 16).take 5 = ["תשא", "ובאת", "מה", "עביד", "להו"] ∧
     (words.drop 21).take 4 = ["אפילו", "ממירעייהו", "ל\"א", "ממורגייהו"]) ∧
    ((context18ap7.drop 13).take 9 = ["ההוא", "מיבעי", "ליה", "לולד", "בעלי", "מומין", "ולתמורת", "בעלי", "מומין"] ∧ (travelVerse true = .timelyJourney ∧ travelVerse true ≠ travelVerse false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtraParticleAndTheJourney
