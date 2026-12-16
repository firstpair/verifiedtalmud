import VerifiedTalmud.Catalog
/-! 58a:6. Take a half column as the unit. Exactly one full column leaves the child short, and the next half reaches the reference. Model the child’s claim of independent recognition on reaching the passage. After partial progress the residual distance is the least further amount needed. -/
namespace Talmud.OneAndAHalfColumnsFromTheVerse
open Catalog

def words : List String := ["אמר", "ליה", "חד", "לחבריה", "הא", "היכא", "כתיבא", "אמר", "ליה", "(דברים", "כח,", "סא)", "גם", "כל", "חלי", "וכל", "מכה", "אשר", "לא", "כתוב", "בספר", "התורה", "הזאת", "אמר", "כמה", "מרחיקנא", "מדוכתא", "פלן", "אמר", "ליה", "אינגד", "פוסתא", "ופלגא", "אמר", "ליה", "אי", "מטאי", "לגביה", "לא", "איצטריכי", "לך"]

abbrev reaches154 (halves : Nat) := 3 ≤ halves

theorem textualCase (n : Nat) :
    ((words.drop 24).take 4 = ["כמה", "מרחיקנא", "מדוכתא", "פלן"] ∧
     (words.drop 30).take 3 = ["אינגד", "פוסתא", "ופלגא"]) ∧
    ((¬ reaches154 n ∧ reaches154 (n+1)) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold reaches154; omega

theorem consequence (readSoFar extra : Nat) :
    ((words.drop 35).take 6 = ["אי", "מטאי", "לגביה", "לא", "איצטריכי", "לך"]) ∧
    (reaches154 (readSoFar + extra) ↔ 3 - readSoFar ≤ extra) := by
  refine ⟨by decide, ?_⟩
  unfold reaches154; omega

end Talmud.OneAndAHalfColumnsFromTheVerse
