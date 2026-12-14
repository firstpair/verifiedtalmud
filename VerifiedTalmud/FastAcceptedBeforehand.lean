import VerifiedTalmud.Catalog
/-! 12a:5–6. The flags record acceptance while it was still day and the fasting itself. Assume the afternoon prayer, from p to q, falls within the afternoon period from m to e, all on one clock. This containment is an assumption of the model. -/
namespace Talmud.FastAcceptedBeforehand
open Catalog

def paragraph5 : List String := ["אמר", "שמואל", "כל", "תענית", "שלא", "קיבל", "עליו", "מבעוד", "יום", "לאו", "שמיה", "תענית", "ואי", "יתיב", "מאי", "אמר", "רבה", "בר", "שילא", "דמי", "למפוחא", "דמליא", "זיקא"]
def paragraph6 : List String := ["אימת", "מקביל", "ליה", "רב", "אמר", "במנחה", "ושמואל", "אמר", "בתפלת", "המנחה", "אמר", "רב", "יוסף", "כוותיה", "דשמואל", "מסתברא", "דכתיב", "במגילת", "תענית", "להן", "כל", "איניש", "דייתי", "עלוהי", "מקדמת", "דנא", "ייסר"]

def words : List String := paragraph5 ++ paragraph6
abbrev fastCounts (accepted fasted : Bool) := accepted && fasted

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 16).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «rav» then decide ((words.drop 26).take 3 = ["רב", "אמר", "במנחה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 35).take 1 = ["יוסף"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 10 = ["כל", "תענית", "שלא", "קיבל", "עליו", "מבעוד", "יום", "לאו", "שמיה", "תענית"]) ∧
    (fastCounts false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m p q e t : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 26).take 7 = ["רב", "אמר", "במנחה", "ושמואל", "אמר", "בתפלת", "המנחה"]) ∧
    (m ≤ p → q ≤ e → p ≤ t → t ≤ q → m ≤ t ∧ t ≤ e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FastAcceptedBeforehand
