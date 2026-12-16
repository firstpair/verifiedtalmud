import VerifiedTalmud.Catalog
/-! 48a:10–11. The first says until his days and the second throughout his days. The shared second word follows different temporal markers. The festival qualification belongs to the hammer report. The second clause refers back to the discussion of doubtfully tithed produce. -/
namespace Talmud.TwoTemporalFormulasForTheHighPriest
open Catalog

def paragraph10 : List String := ["עד", "ימיו", "היה", "פטיש", "מכה", "בירושלים", "בחולו", "של", "מועד"]
def paragraph11 : List String := ["כל", "ימיו", "לא", "היה", "אדם", "צריך", "לשאול", "על", "הדמאי", "כדאמרן"]

def words : List String := paragraph10 ++ paragraph11
abbrev until149 := paragraph10.take 2
abbrev throughout149 := paragraph11.take 2

theorem textualCase  :
    ((words.drop 0).take 6 = ["עד", "ימיו", "היה", "פטיש", "מכה", "בירושלים"] ∧
     (words.drop 9).take 7 = ["כל", "ימיו", "לא", "היה", "אדם", "צריך", "לשאול"]) ∧
    (until149 = ["עד","ימיו"] ∧ throughout149 = ["כל","ימיו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["בחולו", "של", "מועד"] ∧
     (words.drop 16).take 3 = ["על", "הדמאי", "כדאמרן"]) ∧
    (paragraph10.drop 6 = ["בחולו","של","מועד"] ∧ paragraph11.drop 7 = ["על","הדמאי","כדאמרן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoTemporalFormulasForTheHighPriest
