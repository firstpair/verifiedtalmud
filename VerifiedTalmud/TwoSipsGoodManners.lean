import VerifiedTalmud.Catalog
/-! 86b:9. Count the draughts used to finish the cup. Restrict attention to the three counts named in the teaching. -/
namespace Talmud.TwoSipsGoodManners
open Catalog

def words : List String := ["מאי", "טעמא", "כי", "יהבי", "לך", "כסא", "קבלת", "בחד", "זימנא", "אמר", "להו", "מסרבין", "לקטן", "ואין", "מסרבין", "לגדול", "מ\"ט", "אשתיתיה", "בתרי", "זימני", "אמר", "להו", "דתניא", "השותה", "כוסו", "בבת", "אחת", "הרי", "זה", "גרגרן", "שנים", "דרך", "ארץ", "שלשה", "מגסי", "הרוח", "מאי", "טעמא", "לא", "אהדרת", "אפך", "אמר", "להו", "כלה", "הופכת", "פניה", "תנן"]

theorem textualCase (n : Nat) :
    ((words.drop 17).take 3 = ["אשתיתיה", "בתרי", "זימני"]) ∧
    (n = 2 → 1 < n ∧ n < 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    ((words.drop 23).take 13 = ["השותה", "כוסו", "בבת", "אחת", "הרי", "זה", "גרגרן", "שנים", "דרך", "ארץ", "שלשה", "מגסי", "הרוח"]) ∧
    (1 ≤ n → n ≤ 3 → n ≠ 1 → n ≠ 3 → n = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoSipsGoodManners
