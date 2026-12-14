import VerifiedTalmud.Catalog
/-! 22b:14–15. The flags mark that it was lost and that a replacement was offered. Then the first is left to die. The flags mark that the money was lost and that an animal was designated in its stead. Then the money is cast into the Dead Sea. -/
namespace Talmud.LostSinOfferingFoundAfterward
open Catalog

def paragraph14 : List String := ["מתני׳", "המפריש", "חטאת", "ואבדה", "(והפריש)", "אחרת", "תחתיה", "ואחר", "כך", "נמצאת", "הראשונה", "תמות"]
def paragraph15 : List String := ["המפריש", "מעות", "לחטאתו", "ואבדו", "(והפריש)", "חטאת", "תחתיהם", "ואחר", "כך", "נמצאו", "המעות", "יוליכם", "לים", "המלח"]

def words : List String := paragraph14 ++ paragraph15
abbrev firstDies (lost replacementOffered : Bool) : Bool := lost && replacementOffered
abbrev moneyToDeadSea (moneyLost animalOffered : Bool) : Bool := moneyLost && animalOffered

theorem textualCase (l o : Bool) :
    ((words.drop 7).take 5 = ["ואחר", "כך", "נמצאת", "הראשונה", "תמות"]) ∧
    (firstDies l o = true ↔ l = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases o <;> decide

theorem consequence (m a : Bool) :
    ((words.drop 23).take 3 = ["יוליכם", "לים", "המלח"]) ∧
    (moneyToDeadSea m a = true ↔ m = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.LostSinOfferingFoundAfterward
