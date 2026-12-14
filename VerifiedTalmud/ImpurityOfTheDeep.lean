import VerifiedTalmud.Catalog
/-! 63b:10–12. If even one person at the end of the world knew of it; flags: someone knew, the source is a corpse. Only to a corpse, not to other sources of impurity. -/
namespace Talmud.ImpurityOfTheDeep
open Catalog

def paragraph10 : List String := ["ואיזו", "היא", "טומאת", "התהום", "כל", "שאין", "מכירה", "אחד", "בסוף", "העולם", "מכירה", "אחד", "בסוף", "העולם", "אין", "זו", "טומאת", "התהום"]
def paragraph11 : List String := ["היה", "טמון", "בתבן", "או", "בצרורות", "הרי", "זו", "טומאת", "התהום", "בימים", "ובאפילה", "ובנקיקי", "הסלעים", "אין", "זו", "טומאת", "התהום"]
def paragraph12 : List String := ["ולא", "אמרו", "טומאת", "התהום", "אלא", "למת", "בלבד:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev deepImpurity (anyoneKnew corpse : Bool) : Bool := !anyoneKnew && corpse

theorem textualCase (c : Bool) :
    ((words.drop 10).take 8 = ["מכירה", "אחד", "בסוף", "העולם", "אין", "זו", "טומאת", "התהום"]) ∧
    (deepImpurity true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 35).take 7 = ["ולא", "אמרו", "טומאת", "התהום", "אלא", "למת", "בלבד:"]) ∧
    (deepImpurity false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ImpurityOfTheDeep
