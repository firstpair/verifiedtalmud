import VerifiedTalmud.Catalog
/-! 9b:18–19. The offenses share karet but only the fat offering is fixed. Keep both possible answers to the dilemma. Compare equality of penalty with equality of offering scale as independent tests of the new designation. -/
namespace Talmud.RavasCompetingTestsForTwoSinOfferings
open Catalog

def paragraph18 : List String := ["בעי", "רבא", "חטאת", "חלב", "ששחטה", "לשם", "חטאת", "דטומאת", "מקדש", "וקדשיו", "מהו", "מי", "אמרינן", "כרת", "כמותה"]
def paragraph19 : List String := ["או", "דילמא", "אין", "קבוע", "כמותה"]

def words : List String := paragraph18 ++ paragraph19
abbrev questioner := «rava»
abbrev fits (byPenalty samePenalty sameScale : Bool) := if byPenalty then samePenalty else sameScale

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["בעי", "רבא", "חטאת", "חלב"] ∧
     (words.drop 11).take 4 = ["מי", "אמרינן", "כרת", "כמותה"] ∧
     (words.drop 15).take 5 = ["או", "דילמא", "אין", "קבוע", "כמותה"]) ∧
    (questioner = «rava» ∧ fits true true false = true ∧ fits false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["מי", "אמרינן", "כרת", "כמותה"] ∧
     (words.drop 15).take 5 = ["או", "דילמא", "אין", "קבוע", "כמותה"]) ∧
    (fits true p s = fits false p s ↔ p = s) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.RavasCompetingTestsForTwoSinOfferings
