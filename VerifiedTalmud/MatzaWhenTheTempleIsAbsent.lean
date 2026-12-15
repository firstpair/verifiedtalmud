import VerifiedTalmud.Catalog
/-! 120a:14. Track the scope of the argument for first-night matza before the independent evening command is introduced. Count the explicit evening command as an independent basis whether or not the Temple stands. -/
namespace Talmud.MatzaWhenTheTempleIsAbsent
open Catalog

def words : List String := ["אין", "לי", "אלא", "בזמן", "שבית", "המקדש", "קיים", "בזמן", "שאין", "בית", "המקדש", "קיים", "מנין", "ת\"ל", "בערב", "תאכלו", "מצות", "הכתוב", "קבעו", "חובה:"]

abbrev established (standing independentVerse : Bool) := standing || independentVerse

theorem textualCase (t : Bool) :
    ((words.drop 0).take 7 = ["אין", "לי", "אלא", "בזמן", "שבית", "המקדש", "קיים"]) ∧
    (established t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 14).take 6 = ["בערב", "תאכלו", "מצות", "הכתוב", "קבעו", "חובה:"]) ∧
    (established t true ≠ established t false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MatzaWhenTheTempleIsAbsent
