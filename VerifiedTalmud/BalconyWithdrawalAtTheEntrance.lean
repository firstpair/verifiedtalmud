import VerifiedTalmud.Catalog
/-! 60a:1–3. Assume a low balcony otherwise fenced off and no joint eruv. Use cubits for the opening and handbreadths for the partition. Track only when the given explanation applies. Do not infer a ruling outside the stated setting. -/
namespace Talmud.BalconyWithdrawalAtTheEntrance
open Catalog

def paragraph1 : List String := ["ולא", "עירבו", "אם", "יש", "לפניהם", "דקה", "ארבעה", "אינה", "אוסרת", "ואם", "לאו", "אוסרת"]
def paragraph2 : List String := ["הכא", "במאי", "עסקינן", "בדלא", "גבוה", "מרפסת", "עשרה"]
def paragraph3 : List String := ["ואי", "לא", "גבוה", "מרפסת", "עשרה", "כי", "קא", "עביד", "דקה", "מאי", "הוי", "במגופפת", "עד", "עשר", "אמות", "דכיון", "דעביד", "דקה", "איסתלוקי", "איסתלוק", "ליה", "מהכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev withdrawal (opening partition : Nat) := opening ≤ 10 ∧ 4 ≤ partition

theorem textualCase (n : Nat) :
    ((words.drop 2).take 10 = ["אם", "יש", "לפניהם", "דקה", "ארבעה", "אינה", "אוסרת", "ואם", "לאו", "אוסרת"] ∧
     (words.drop 30).take 4 = ["במגופפת", "עד", "עשר", "אמות"]) ∧
    (¬ withdrawal 10 n ∧ withdrawal 10 (n+1) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold withdrawal
  omega

theorem consequence (w n : Nat) :
    ((words.drop 34).take 7 = ["דכיון", "דעביד", "דקה", "איסתלוקי", "איסתלוק", "ליה", "מהכא"]) ∧
    (withdrawal w (4+n) ↔ w ≤ 10) := by
  refine ⟨by decide, ?_⟩
  unfold withdrawal
  omega

end Talmud.BalconyWithdrawalAtTheEntrance
