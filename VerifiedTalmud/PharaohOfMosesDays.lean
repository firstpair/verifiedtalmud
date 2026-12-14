import VerifiedTalmud.Catalog
/-! 18a:12–13. Counting in handbreadths, a cubit is six and a span three: he was a cubit tall, his beard a cubit, his parmashtak a cubit and a span, 21 handbreadths in all. Avitul (אביטול ספרא) has no catalog entry, and Rav Pappa’s name is bracketed in the text, so neither is named. The flags mark that he was a sorcerer and that he hid his needs to seem a god. He went to the water early to relieve himself unseen. -/
namespace Talmud.PharaohOfMosesDays
open Catalog

def paragraph12 : List String := ["ואמר", "אביטול", "ספרא", "משמיה", "דרב", "(פפא)", "פרעה", "שהיה", "בימי", "משה", "הוא", "אמה", "וזקנו", "אמה", "ופרמשתקו", "אמה", "וזרת", "לקיים", "מה", "שנאמר", "(דניאל", "ד,", "יד)", "ושפל", "אנשים", "יקים", "עליה"]
def paragraph13 : List String := ["ואמר", "אביטול", "ספרא", "משמיה", "דרב", "(פפא)", "פרעה", "שהיה", "בימי", "משה", "אמגושי", "היה", "שנאמר", "(שמות", "ז,", "טו)", "הנה", "יוצא", "המימה", "וגו':"]

def words : List String := paragraph12 ++ paragraph13
abbrev height (cubit span : Nat) : Nat := cubit + cubit + (cubit + span)
abbrev goesToWater (sorcerer hidesNeeds : Bool) : Bool := sorcerer && hidesNeeds

def inPassage (p : Person) : Bool :=
  if p = «pharaoh» then decide ((words.drop 6).take 3 = ["פרעה", "שהיה", "בימי"]) else
  if p = «moses» then decide ((words.drop 8).take 2 = ["בימי", "משה"]) else
  false

theorem textualCase  :
    (inPassage «pharaoh» = true ∧
     inPassage «moses» = true ∧
     (words.drop 10).take 7 = ["הוא", "אמה", "וזקנו", "אמה", "ופרמשתקו", "אמה", "וזרת"]) ∧
    (height 6 3 = 21) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «pharaoh» = true ∧
     inPassage «moses» = true ∧
     (words.drop 33).take 6 = ["פרעה", "שהיה", "בימי", "משה", "אמגושי", "היה"]) ∧
    (goesToWater true true = true ∧ goesToWater false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PharaohOfMosesDays
