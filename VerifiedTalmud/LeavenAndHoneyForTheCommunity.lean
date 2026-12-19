import VerifiedTalmud.Catalog
/-! 58a:4. Them. Two loaves and first fruits. -/
namespace Talmud.LeavenAndHoneyForTheCommunity
open Catalog

def words : List String := ["יכול", "לא", "יהא", "יחיד", "מביא", "שאינו", "מביא", "חובתו", "כיוצא", "בה", "אבל", "יהא", "ציבור", "מביא", "שמביא", "חובתו", "כיוצא", "בה", "ת\"ל", "אותם", "ומה", "יש", "לך", "להביא", "שתי", "הלחם", "מן", "השאור", "ובכורים", "מן", "הדבש"]

abbrev excluded3815 : Bool := false

theorem textualCase  :
    ((words.drop 18).take 2 = ["ת\"ל", "אותם"]) ∧
    (excluded3815 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 7 = ["שתי", "הלחם", "מן", "השאור", "ובכורים", "מן", "הדבש"]) ∧
    (excluded3815 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenAndHoneyForTheCommunity
