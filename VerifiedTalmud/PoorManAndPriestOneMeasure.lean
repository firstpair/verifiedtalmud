import VerifiedTalmud.Catalog
/-! 2b:6–7. The flags mark that the baraita’s start and end times agree with the mishna’s. The end of the poor man’s meal is earlier than the end of the first watch, so the latter clause certainly disagrees; a contradiction exists unless both times agree. The numbers stand for the moment the poor man sits down to eat and the moment the priest may eat teruma. The Gemara answers that they are one measure, so the first clause does not disagree. -/
namespace Talmud.PoorManAndPriestOneMeasure
open Catalog

def paragraph6 : List String := ["סיפא", "ודאי", "פליגא", "אמתניתין.", "רישא", "מי", "לימא", "פליגא", "אמתניתין."]
def paragraph7 : List String := ["לא", "עני", "וכהן", "חד", "שיעורא", "הוא."]

def words : List String := paragraph6 ++ paragraph7
abbrev disagree (sameStart sameEnd : Bool) : Bool := !(sameStart && sameEnd)
abbrev sameTime (poorStart priestStart : Nat) : Bool := poorStart == priestStart

theorem textualCase (s : Bool) :
    ((words.drop 0).take 3 = ["סיפא", "ודאי", "פליגא"]) ∧
    (disagree s false = true ∧ disagree true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Nat) :
    ((words.drop 9).take 5 = ["לא", "עני", "וכהן", "חד", "שיעורא"]) ∧
    (sameTime t t = true ∧ disagree true true = false) := by
  refine ⟨by decide, ?_⟩
  simp [sameTime, disagree]

end Talmud.PoorManAndPriestOneMeasure
