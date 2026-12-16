import VerifiedTalmud.Catalog
/-! 40a:5. Track placing hands and pouring the remaining blood as separate duties. The comparison supplies both duties. This does not decide whether omission invalidates the offering. -/
namespace Talmud.TwoDutiesOfTheAtonementBull
open Catalog

def words : List String := ["מיבעי", "ליה", "לכדתניא", "לפי", "שלא", "למדנו", "לפר", "יוה\"כ", "לסמיכה", "ושירי", "הדם", "מנין", "ת\"ל", "כן", "יעשה"]

abbrev duties350 (hands remainder : Bool) := hands && remainder

theorem textualCase (a : Bool) :
    ((words.drop 8).take 3 = ["לסמיכה", "ושירי", "הדם"]) ∧
    (duties350 a (!a) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 12).take 3 = ["ת\"ל", "כן", "יעשה"]) ∧
    (duties350 a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoDutiesOfTheAtonementBull
