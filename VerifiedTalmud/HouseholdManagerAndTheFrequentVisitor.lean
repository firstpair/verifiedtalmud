import VerifiedTalmud.Catalog
/-! 48b:11–12. Classify the examples of management, without assuming that a single act establishes legal status. Count bringing in and sending out separately in each sphere. -/
namespace Talmud.HouseholdManagerAndTheFrequentVisitor
open Catalog

def paragraph11 : List String := ["תנא", "בן", "בית", "שאמרו", "לא", "שנכנס", "ויוצא", "ברגליו", "אלא", "מכניס", "לו", "פועלין", "ומוציא", "לו", "פועלין", "מכניס", "לו", "פירות", "ומוציא", "לו", "פירות"]
def paragraph12 : List String := ["ומאי", "שנא", "הני", "משום", "דמורו", "בה", "התירא"]

def words : List String := paragraph11 ++ paragraph12
inductive Activity where | visit | hire | dismiss | receive | dispatch deriving DecidableEq
abbrev staff := [Activity.hire,.dismiss]
abbrev produce := [Activity.receive,.dispatch]
abbrev management := staff ++ produce

theorem textualCase (a : Activity) :
    ((words.drop 4).take 4 = ["לא", "שנכנס", "ויוצא", "ברגליו"] ∧
     (words.drop 9).take 12 = ["מכניס", "לו", "פועלין", "ומוציא", "לו", "פועלין", "מכניס", "לו", "פירות", "ומוציא", "לו", "פירות"]) ∧
    (a ∉ management ↔ a = .visit) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 9).take 6 = ["מכניס", "לו", "פועלין", "ומוציא", "לו", "פועלין"] ∧
     (words.drop 15).take 6 = ["מכניס", "לו", "פירות", "ומוציא", "לו", "פירות"]) ∧
    (management.Nodup ∧ management.length = 4 ∧ staff.length = produce.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseholdManagerAndTheFrequentVisitor
