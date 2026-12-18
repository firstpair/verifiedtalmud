import VerifiedTalmud.Catalog
/-! 53a:14. Use zero-based clause starts. Count the two adjacent terms for incitement separately and the final three-word phrase as one entry. Check the last four boundaries against the Hebrew text including the full final phrase. -/
namespace Talmud.TheOrderOfTheMishnaList
open Catalog

def words : List String := ["מתני׳", "אלו", "הן", "הנסקלין", "הבא", "על", "האם", "ועל", "אשת", "האב", "ועל", "הכלה", "ועל", "הזכור", "ועל", "הבהמה", "והאשה", "המביאה", "את", "הבהמה", "והמגדף", "והעובד", "עבודת", "כוכבים", "והנותן", "מזרעו", "למולך", "ובעל", "אוב", "וידעוני", "והמחלל", "את", "השבת", "והמקלל", "אביו", "ואמו", "והבא", "על", "נערה", "המאורסה", "והמסית", "והמדיח", "והמכשף", "ובן", "סורר", "ומורה"]

def starts2085 : List Nat := [4,7,10,12,14,16,20,21,24,27,29,30,33,36,40,41,42,43]

theorem textualCase  :
    ((words.drop 0).take 4 = ["מתני׳", "אלו", "הן", "הנסקלין"] ∧
     (words.drop 40).take 6 = ["והמסית", "והמדיח", "והמכשף", "ובן", "סורר", "ומורה"]) ∧
    (starts2085.length = 18 ∧ starts2085.Pairwise (· < ·) ∧ starts2085.all (fun i => decide (i < words.length)) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 6 = ["והמסית", "והמדיח", "והמכשף", "ובן", "סורר", "ומורה"]) ∧
    (starts2085.drop 14 = [40,41,42,43] ∧ words.drop 40 = ["והמסית","והמדיח","והמכשף","ובן","סורר","ומורה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheOrderOfTheMishnaList
