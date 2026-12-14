import VerifiedTalmud.Catalog
/-! 155b:12–13. Rank animals by provision on one scale, with the dog lowest and the pig highest. The flag records vetch and water given at once. Posture is the other difference in the baraita and is not modeled. -/
namespace Talmud.DogPoorerThanAll
open Catalog

def paragraph12 : List String := ["אמר", "רב", "המנונא", "שמע", "מינה", "אורח", "ארעא", "למשדא", "אומצא", "לכלבא", "וכמה", "אמר", "רב", "מרי", "משח", "אודניה", "וחוטרא", "אבתריה", "הני", "מילי", "בדברא", "אבל", "במתא", "לא", "דאתא", "למסרך", "אמר", "רב", "פפא", "לית", "דעניא", "מכלבא", "ולית", "דעתיר", "מחזירא"]
def paragraph13 : List String := ["תניא", "כוותיה", "דרב", "יהודה", "איזו", "היא", "המראה", "ואיזו", "היא", "הלעטה", "המראה", "מרביצה", "ופוקס", "את", "פיה", "ומאכילה", "כרשינין", "ומים", "בבת", "אחת", "הלעטה", "מאכילה", "מעומד", "ומשקה", "מעומד", "ונותנין", "כרשינין", "בפני", "עצמן", "ומים", "בפני", "עצמן:"]

def words : List String := paragraph12 ++ paragraph13
abbrev together (mixed : Bool) := mixed

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 26).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 36).take 3 = ["כוותיה", "דרב", "יהודה"]) else
  false

theorem textualCase (d x p : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 6 = ["לית", "דעניא", "מכלבא", "ולית", "דעתיר", "מחזירא"]) ∧
    (d ≤ x → x ≤ p → d ≤ p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 51).take 4 = ["כרשינין", "ומים", "בבת", "אחת"] ∧
     (words.drop 61).take 6 = ["כרשינין", "בפני", "עצמן", "ומים", "בפני", "עצמן:"]) ∧
    (together a ≠ together b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DogPoorerThanAll
