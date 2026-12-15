import VerifiedTalmud.Catalog
/-! 7b:11–12. The first flag says there was awareness at the beginning, the second awareness at the end. With awareness at the beginning but not at the end, the goat suspends the punishment. The list holds the three sins the verse calls impurities: idol worship, forbidden relations and bloodshed. -/
namespace Talmud.ThreeImpuritiesAndTheSuspendingGoat
open Catalog

def paragraph11 : List String := ["ומנין", "ליש", "בה", "ידיעה", "בתחלה", "ואין", "בה", "ידיעה", "בסוף", "ששעיר", "זה", "תולה", "ת\"ל", "לכל", "חטאתם", "חייבי", "חטאות", "במשמע"]
def paragraph12 : List String := ["אמר", "מר", "יש", "לי", "בענין", "זה", "להביא", "ג'", "טומאות", "טומאת", "ע\"ז", "וטומאת", "גילוי", "עריות", "וטומאת", "שפיכות", "דמים"]

def words : List String := paragraph11 ++ paragraph12
abbrev suspends (atStart atEnd : Bool) : Bool := atStart && !atEnd
abbrev impurities : List String := ["idol worship", "forbidden relations", "bloodshed"]

theorem textualCase (e : Bool) :
    ((words.drop 0).take 12 = ["ומנין", "ליש", "בה", "ידיעה", "בתחלה", "ואין", "בה", "ידיעה", "בסוף", "ששעיר", "זה", "תולה"]) ∧
    (suspends true e = !e ∧ suspends false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 29).take 6 = ["וטומאת", "גילוי", "עריות", "וטומאת", "שפיכות", "דמים"]) ∧
    (impurities.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeImpuritiesAndTheSuspendingGoat
