import VerifiedTalmud.Catalog
/-! 110b:5–6. The narrative marks sixteen as the boundary. Only the parity of the following count matters for the total. Every positive even increment admits another distinct even total beyond the boundary. -/
namespace Talmud.TheUnknownCountAfterSixteenCups
open Catalog

def paragraph5 : List String := ["כי", "הא", "דההוא", "גברא", "דגרשה", "לדביתהו", "(אזיל)", "אינסבה", "לחנואה", "כל", "יומא", "הוה", "אזיל", "ושתי", "חמרא", "הוה", "קא", "עבדא", "ליה", "כשפים", "ולא", "קא", "מהניא", "לה", "ביה", "משום", "דהוה", "מזדהר", "בנפשיה", "בזוגא"]
def paragraph6 : List String := ["יומא", "חד", "אשתי", "טובא", "ולא", "הוה", "ידע", "כמה", "שתי", "עד", "שיתסר", "הוה", "צייל", "ואיזדהר", "בנפשיה", "מכאן", "ואילך", "לא", "הוה", "צייל", "ולא", "איזדהר", "בנפשיה", "אפיקתיה", "בזוגא", "כי", "הוה", "אזיל", "גס", "ביה", "ההוא", "טייעא", "א\"ל", "גברא", "קטילא", "הוא", "דאזיל", "הכא", "אזיל", "חבקיה", "לדיקלא", "צווח", "דיקלא", "ופקע", "הוא"]

def words : List String := paragraph5 ++ paragraph6
abbrev even63 (cups : Nat) := cups % 2 = 0

theorem textualCase (n : Nat) :
    ((words.drop 39).take 6 = ["עד", "שיתסר", "הוה", "צייל", "ואיזדהר", "בנפשיה"] ∧
     (words.drop 45).take 8 = ["מכאן", "ואילך", "לא", "הוה", "צייל", "ולא", "איזדהר", "בנפשיה"]) ∧
    (even63 (16+n) ↔ even63 n) := by
  refine ⟨by decide, ?_⟩
  unfold even63
  omega

theorem consequence (n : Nat) :
    ((words.drop 53).take 2 = ["אפיקתיה", "בזוגא"]) ∧
    (even63 (18+2*n) ∧ even63 (20+2*n) ∧ 18+2*n ≠ 20+2*n) := by
  refine ⟨by decide, ?_⟩
  unfold even63
  omega

end Talmud.TheUnknownCountAfterSixteenCups
