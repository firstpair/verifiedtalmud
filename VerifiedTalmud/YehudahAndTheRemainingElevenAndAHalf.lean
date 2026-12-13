import VerifiedTalmud.Catalog
/-! 5b:12–13. Count half-handbreadths. Subtracting seventeen half-units for ark and cover leaves twenty-three exactly when the original height is forty half-units, or twenty handbreadths. Compare the suggested eleven and a half with a ten-handbreadth minimum. In half-units only three integer heights meet the latter but fall short of the former. -/
namespace Talmud.YehudahAndTheRemainingElevenAndAHalf
open Catalog

def paragraph12 : List String := ["ארון", "וכפורת", "כמה", "הוי", "להו", "תמניא", "ופלגא", "פשו", "להו", "חד", "סרי", "ופלגא", "אימא", "סוכה", "עד", "דהויא", "חד", "סרי", "ופלגא"]
def paragraph13 : List String := ["אלא", "לרבי", "יהודה", "הלכתא", "גמירי", "לה", "דאמר", "ר'", "חייא", "בר", "אשי", "אמר", "רב", "שיעורין", "חציצין", "ומחיצין", "הלכה", "למשה", "מסיני"]

def words : List String := paragraph12 ++ paragraph13
def clearance (total ark : Nat) := total-ark

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["לרבי", "יהודה"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 27).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 30).take 3 = ["אמר", "רב", "שיעורין"]) else
  if p = «moses» then decide ((words.drop 36).take 1 = ["למשה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     (words.drop 0).take 7 = ["ארון", "וכפורת", "כמה", "הוי", "להו", "תמניא", "ופלגא"] ∧
     (words.drop 7).take 5 = ["פשו", "להו", "חד", "סרי", "ופלגא"]) ∧
    (clearance n 17 = 23 ↔ n = 40) := by
  refine ⟨by decide, ?_⟩
  unfold clearance
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     (words.drop 12).take 7 = ["אימא", "סוכה", "עד", "דהויא", "חד", "סרי", "ופלגא"] ∧
     (words.drop 19).take 6 = ["אלא", "לרבי", "יהודה", "הלכתא", "גמירי", "לה"]) ∧
    ((20 ≤ n ∧ n < clearance 40 17) ↔ n = 20 ∨ n = 21 ∨ n = 22) := by
  refine ⟨by decide, ?_⟩
  unfold clearance
  omega

end Talmud.YehudahAndTheRemainingElevenAndAHalf
