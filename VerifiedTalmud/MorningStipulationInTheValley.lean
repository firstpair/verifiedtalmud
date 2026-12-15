import VerifiedTalmud.Catalog
/-! 107a:1. Hold the morning washing and all-day stipulation fixed. Shortage represents the exigency in the reported valley. The first report requires exigency. The second agrees with Rav even under ordinary conditions. -/
namespace Talmud.MorningStipulationInTheValley
open Catalog

def words : List String := ["פקתא", "דערבות", "כגון", "אתון", "דלא", "שכיחי", "לכו", "מיא", "משו", "ידייכו", "מצפרא", "ואתנו", "עלייהו", "לכולא", "יומא", "איכא", "דאמרי", "בשעת", "הדחק", "אין", "שלא", "בשעת", "הדחק", "לא", "ופליגא", "דרב", "ואיכא", "דאמרי", "אפילו", "שלא", "בשעת", "הדחק", "נמי", "והיינו", "דרב"]

abbrev permitted (broad shortage : Bool) := broad || shortage

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 24).take 2 = ["ופליגא", "דרב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 4 = ["דלא", "שכיחי", "לכו", "מיא"] ∧
     (words.drop 8).take 7 = ["משו", "ידייכו", "מצפרא", "ואתנו", "עלייהו", "לכולא", "יומא"]) ∧
    (permitted b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 17).take 9 = ["בשעת", "הדחק", "אין", "שלא", "בשעת", "הדחק", "לא", "ופליגא", "דרב"] ∧
     (words.drop 28).take 7 = ["אפילו", "שלא", "בשעת", "הדחק", "נמי", "והיינו", "דרב"]) ∧
    (permitted false s ≠ permitted true s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MorningStipulationInTheValley
