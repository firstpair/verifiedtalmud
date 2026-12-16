import VerifiedTalmud.Catalog
/-! 105a:1. The majority of the limb left while the relevant half of the animal remained. The animal criterion gives the opposite answer here. The dilemma matters precisely when the two measures disagree. -/
namespace Talmud.UnresolvedChoiceOfTheLargerUnit
open Catalog

def words : List String := ["בתר", "רוב", "אבר", "שדינן", "ליה", "והא", "נפק", "ליה", "או", "דלמא", "בתר", "בהמה", "שדינן", "ליה", "תיקו"]

abbrev left353 (useLimb limb animal : Bool) := if useLimb then limb else animal

theorem textualCase  :
    ((words.drop 0).take 8 = ["בתר", "רוב", "אבר", "שדינן", "ליה", "והא", "נפק", "ליה"]) ∧
    (left353 true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l a : Bool) :
    ((words.drop 8).take 7 = ["או", "דלמא", "בתר", "בהמה", "שדינן", "ליה", "תיקו"]) ∧
    (left353 true l a ≠ left353 false l a ↔ l ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

end Talmud.UnresolvedChoiceOfTheLargerUnit
