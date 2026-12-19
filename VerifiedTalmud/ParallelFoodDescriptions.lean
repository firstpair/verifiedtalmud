import VerifiedTalmud.Catalog
/-! 67b:15. Index the historical wording only. The fever entry pairs red meat with diluted wine. No effectiveness claim is made. Both entries mention coals. The cut and the description of the wine each distinguish the two entries independently. -/
namespace Talmud.ParallelFoodDescriptions
open Catalog

def words : List String := ["לשימשא", "בישרא", "סומקא", "אגומרי", "וחמרא", "מרקא", "לתלגא", "בישרא", "שמינא", "אגומרי", "וחמרא", "חייא"]

inductive Entry where
  | fever | chills
  deriving DecidableEq
inductive Cut where
  | red | fatty
  deriving DecidableEq
inductive Wine where
  | diluted | undiluted
  deriving DecidableEq
def pairing : Entry → Cut × Wine
  | .fever => (.red, .diluted)
  | .chills => (.fatty, .undiluted)
def preparation (_e : Entry) := "אגומרי"

theorem textualCase (e : Entry) :
    ((words.drop 0).take 6 = ["לשימשא", "בישרא", "סומקא", "אגומרי", "וחמרא", "מרקא"]) ∧
    (pairing e = (.red, .diluted) ↔ e = .fever) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e f : Entry) :
    ((words.drop 6).take 6 = ["לתלגא", "בישרא", "שמינא", "אגומרי", "וחמרא", "חייא"]) ∧
    (preparation e = preparation f ∧ ((pairing e).1 = (pairing f).1 ↔ (pairing e).2 = (pairing f).2) ∧ (pairing .chills = (.fatty, .undiluted))) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.ParallelFoodDescriptions
