import VerifiedTalmud.Catalog
/-! 80b:12–13. Index by whole days and take the term to be the final agreed day. Under Rav Ḥisda’s qualification the only return day for which a delay of one day changes this liability is the final day. A return on the same day can fall outside a shorter borrowing term yet within a longer one exactly in the intervening interval. The objection about unpaid custody is separate from this comparison of borrower liability. -/
namespace Talmud.HisdaAndTheBorrowedAnimalsReturn
open Catalog

def paragraph12 : List String := ["וכולן", "שאמרו", "טול", "את", "שלך", "והבא", "מעות", "שומר", "חנם", "תנן", "התם", "אמר", "לו", "שואל", "שלח", "ושלחה", "ומתה", "חייב", "וכן", "בשעה", "שמחזירה"]
def paragraph13 : List String := ["אמר", "רפרם", "בר", "פפא", "אמר", "רב", "חסדא", "לא", "שנו", "אלא", "שהחזירה", "בתוך", "ימי", "שאילתה", "אבל", "לאחר", "ימי", "שאילתה", "פטור", "מתיב", "רב", "נחמן", "בר", "פפא", "וכולן", "שאמרו", "טול", "את", "שלך", "והבא", "מעות", "שומר", "חנם"]

def words : List String := paragraph12 ++ paragraph13
def covered (sent term : Nat) := sent ≤ term

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 26).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (d t : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 18).take 3 = ["וכן", "בשעה", "שמחזירה"] ∧
     (words.drop 30).take 10 = ["אלא", "שהחזירה", "בתוך", "ימי", "שאילתה", "אבל", "לאחר", "ימי", "שאילתה", "פטור"]) ∧
    ((covered d t ∧ ¬ covered (d+1) t) ↔ d = t) := by
  refine ⟨by decide, ?_⟩
  unfold covered
  omega

theorem consequence (a b d : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 7 = ["טול", "את", "שלך", "והבא", "מעות", "שומר", "חנם"] ∧
     (words.drop 35).take 5 = ["אבל", "לאחר", "ימי", "שאילתה", "פטור"]) ∧
    ((¬ covered d a ∧ covered d b) ↔ a+1 ≤ d ∧ d ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold covered
  omega

end Talmud.HisdaAndTheBorrowedAnimalsReturn
