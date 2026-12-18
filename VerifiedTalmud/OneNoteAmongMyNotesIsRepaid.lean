import VerifiedTalmud.Catalog
/-! 173a:19. The flags say whether one debtor has two notes and whether the note is the larger. The larger is repaid, the smaller is not. -/
namespace Talmud.OneNoteAmongMyNotesIsRepaid
open Catalog

def words : List String := ["מתני׳", "האומר", "לבנו", "שטר", "בין", "שטרותי", "פרוע", "ואיני", "יודע", "אי", "זהו", "שטרות", "כולן", "פרועין", "נמצא", "לאחד", "שם", "שנים", "הגדול", "פרוע", "והקטן", "אינו", "פרוע:"]

abbrev repaid2425 (oneDebtorTwoNotes larger : Bool) : Bool := !oneDebtorTwoNotes || larger

theorem textualCase  :
    ((words.drop 3).take 11 = ["שטר", "בין", "שטרותי", "פרוע", "ואיני", "יודע", "אי", "זהו", "שטרות", "כולן", "פרועין"]) ∧
    (repaid2425 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 14).take 9 = ["נמצא", "לאחד", "שם", "שנים", "הגדול", "פרוע", "והקטן", "אינו", "פרוע:"]) ∧
    (repaid2425 true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.OneNoteAmongMyNotesIsRepaid
