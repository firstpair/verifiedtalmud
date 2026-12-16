import VerifiedTalmud.Catalog
/-! 7b:2. The exception covers both male and female servants belonging to her. The model concerns access to observe this proceeding. For women wishing to observe, read the general permission subject to the earlier explicit exception for her own household servants. -/
namespace Talmud.TheExceptionToPublicAttendance
open Catalog

def words : List String := ["וכל", "הרוצה", "לראות", "בא", "לראות", "חוץ", "מעבדיה", "ושפחותיה", "מפני", "שלבה", "גס", "בהן", "וכל", "הנשים", "מותרות", "לראותה", "שנאמר", "(יחזקאל", "כג,", "מח)", "ונוסרו", "כל", "הנשים", "ולא", "תעשינה", "כזמתכנה"]

abbrev mayAttend142 (wants ownServant : Bool) := wants && !ownServant

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["וכל", "הרוצה", "לראות", "בא", "לראות", "חוץ", "מעבדיה", "ושפחותיה"]) ∧
    (mayAttend142 true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    ((words.drop 8).take 4 = ["מפני", "שלבה", "גס", "בהן"] ∧
     (words.drop 12).take 4 = ["וכל", "הנשים", "מותרות", "לראותה"]) ∧
    (mayAttend142 w false = w ∧ mayAttend142 w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheExceptionToPublicAttendance
