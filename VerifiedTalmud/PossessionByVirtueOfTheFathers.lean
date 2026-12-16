import VerifiedTalmud.Catalog
/-! 32b:14. Contrast the proposed fresh-act reading with the persistence reading, holding the first possession fixed. In the answer ancestral possession suffices without renewal. Comparing both readings isolates a prior possession with no new act. -/
namespace Talmud.PossessionByVirtueOfTheFathers
open Catalog

def words : List String := ["והא", "כתיב", "אשר", "ירשו", "אבותיך", "וירשתה", "הכי", "קאמר", "כיון", "דירשו", "אבותיך", "ירשת", "את"]

abbrev possess456 (persists original renewed : Bool) := (persists && original) || renewed

theorem textualCase (r : Bool) :
    ((words.drop 2).take 4 = ["אשר", "ירשו", "אבותיך", "וירשתה"]) ∧
    (possess456 false true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a r : Bool) :
    ((words.drop 8).take 5 = ["כיון", "דירשו", "אבותיך", "ירשת", "את"]) ∧
    (possess456 true a r ≠ possess456 false a r ↔ a = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.PossessionByVirtueOfTheFathers
