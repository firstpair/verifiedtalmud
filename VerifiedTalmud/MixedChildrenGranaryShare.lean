import VerifiedTalmud.Catalog
/-! 99a:13. One is a priest and one belongs to a priest’s household as a slave. Both statuses allow eating in this case. Exactly one child is the priest. Swapping their identities preserves the single share at the granary. -/
namespace Talmud.MixedChildrenGranaryShare
open Catalog

def words : List String := ["כהנת", "שנתערב", "ולדה", "בולד", "שפחתה", "הרי", "אלו", "אוכלים", "בתרומה", "וחולקין", "חלק", "אחד", "בגורן"]

def priestShares (firstIsPriest : Bool) := (if firstIsPriest then 1 else 0 : Nat)
def eaters (priest slaveOfPriest : Nat) := priest + slaveOfPriest

theorem textualCase  :
    ((words.drop 0).take 9 = ["כהנת", "שנתערב", "ולדה", "בולד", "שפחתה", "הרי", "אלו", "אוכלים", "בתרומה"]) ∧
    (eaters 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (first : Bool) :
    ((words.drop 9).take 4 = ["וחולקין", "חלק", "אחד", "בגורן"]) ∧
    (priestShares first + priestShares (!first) = 1) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

end Talmud.MixedChildrenGranaryShare
