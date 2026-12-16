import VerifiedTalmud.Catalog
/-! 8b:13. True denotes camel and pulling respectively. The customary pairings are identified on 9a. For either animal exactly one handler uses the usual method. The ruling follows on 9a. -/
namespace Talmud.PairedAnimalHandlers
open Catalog

def words : List String := ["ת\"ש", "שנים", "שהיו", "מושכין", "בגמל", "ומנהיגין", "בחמור", "או", "שהיה", "אחד", "מושך", "ואחד", "מנהיג"]

abbrev ordinary505 (camel pulls : Bool) := camel == pulls

theorem textualCase (c : Bool) :
    ((words.drop 3).take 4 = ["מושכין", "בגמל", "ומנהיגין", "בחמור"]) ∧
    (ordinary505 c c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 9).take 4 = ["אחד", "מושך", "ואחד", "מנהיג"]) ∧
    (ordinary505 c true ≠ ordinary505 c false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PairedAnimalHandlers
