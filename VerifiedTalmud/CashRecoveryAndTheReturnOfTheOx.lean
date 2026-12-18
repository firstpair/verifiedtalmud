import VerifiedTalmud.Catalog
/-! 46b:1–2. Rav and Shmuel disagree about reversing the sale at Bava Kamma 46a:11. Hold the buyer’s demand for money fixed. Retention of the ox as payment gives no cash recovery. The reply isolates a seller able to repay. Compare the two financial situations with a fixed legal classification. -/
namespace Talmud.CashRecoveryAndTheReturnOfTheOx
open Catalog

def paragraph1 : List String := ["ואי", "ליכא", "לאשתלומי", "מיניה", "לישקליה", "לתורא", "בזוזי", "דאמרי", "אנשי", "ממרי", "רשוותך", "פארי", "אפרע"]
def paragraph2 : List String := ["לא", "צריכא", "דאיכא", "לאשתלומי", "מיניה"]

def words : List String := paragraph1 ++ paragraph2
def context46ap11 : List String := ["אי", "נמי", "לכי", "הא", "דאתמר", "המוכר", "שור", "לחבירו", "ונמצא", "נגחן", "רב", "אמר", "הרי", "זה", "מקח", "טעות", "ושמואל", "אמר", "יכול", "שיאמר", "לו", "לשחיטה", "מכרתיו", "לך"]
abbrev cash1911 (reversal solvent : Bool) := reversal && solvent
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context46ap11.drop 10).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context46ap11.drop 16).take 1 = ["ושמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["ואי", "ליכא", "לאשתלומי", "מיניה"] ∧
     (words.drop 4).take 3 = ["לישקליה", "לתורא", "בזוזי"]) ∧
    (cash1911 true s = cash1911 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["ממרי", "רשוותך", "פארי", "אפרע"] ∧
     (words.drop 13).take 5 = ["לא", "צריכא", "דאיכא", "לאשתלומי", "מיניה"]) ∧
    (cash1911 r true ≠ cash1911 r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CashRecoveryAndTheReturnOfTheOx
