import VerifiedTalmud.Catalog
/-! 61a:8. The flags mark that we follow Rabbi Meir and that he said “until before Passover.” A vow until Passover forbids until it arrives under either view. The flags are as before. A man does not put himself into doubt, so Rabbi Meir reads it as forbidding until the festival arrives; otherwise it ends earlier. -/
namespace Talmud.UntilPassoverAndRabbiMeir
open Catalog

def words : List String := ["עד", "הפסח", "אסור", "כו':", "למימרא", "דרבי", "מאיר", "סבר", "לא", "מעייל", "איניש", "נפשיה"]

abbrev forbiddenUntilArrives (meirView saidBefore : Bool) : Bool := meirView || !saidBefore

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["דרבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["עד", "הפסח", "אסור", "כו':"]) ∧
    (forbiddenUntilArrives m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 4 = ["לא", "מעייל", "איניש", "נפשיה"]) ∧
    (forbiddenUntilArrives m s = false ↔ m = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.UntilPassoverAndRabbiMeir
