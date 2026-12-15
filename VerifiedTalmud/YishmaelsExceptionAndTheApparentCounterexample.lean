import VerifiedTalmud.Catalog
/-! 66a:15. Compare a mistaken premise at the outset with the later change in the aligned explanation. The test concerns availability of this ground for dissolving the vow. The incident is evidence for the additional position of Yishmael. Keep the other prerequisites fixed. -/
namespace Talmud.YishmaelsExceptionAndTheApparentCounterexample
open Catalog

def words : List String := ["גמ׳", "מעשה", "לסתור", "חסורי", "מחסרא", "והכי", "קתני", "ר'", "ישמעאל", "אומר", "אפילו", "כעורה", "ונעשת", "נאה", "שחורה", "ונעשת", "לבנה", "קצרה", "ונעשת", "ארוכה", "מעשה", "באחד", "שנדר", "מבת", "אחותו", "והכניסוה", "לבית", "ר'", "ישמעאל", "וייפוה", "וכו'"]

abbrev grounds (yishmael laterChange : Bool) := !laterChange || yishmael

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 8).take 2 = ["ישמעאל", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["גמ׳", "מעשה", "לסתור", "חסורי", "מחסרא"] ∧
     (words.drop 8).take 6 = ["ישמעאל", "אומר", "אפילו", "כעורה", "ונעשת", "נאה"]) ∧
    (grounds true l ≠ grounds false l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 25).take 6 = ["והכניסוה", "לבית", "ר'", "ישמעאל", "וייפוה", "וכו'"]) ∧
    (grounds y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.YishmaelsExceptionAndTheApparentCounterexample
