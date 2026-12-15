import VerifiedTalmud.Catalog
/-! 96b:3–4. The flags mark new phylacteries and Rabbi Yehuda’s view. Rabbi Meir permits new and old; Rabbi Yehuda forbids new ones and permits old. The flags mark a positive commandment and that it is time-bound. Since they agree a woman may bring them in, phylacteries are taken as not time-bound, and women are obligated in such commandments. -/
namespace Talmud.FoundPhylacteriesNewAndOld
open Catalog

def paragraph3 : List String := ["אלא", "האי", "תנא", "היא", "דתניא", "המוצא", "תפילין", "מכניסן", "זוג", "זוג", "אחד", "האיש", "ואחד", "האשה", "אחד", "חדשות", "ואחד", "ישנות", "דברי", "ר\"מ", "ר'", "יהודה", "אוסר", "בחדשות", "ומתיר", "בישנות"]
def paragraph4 : List String := ["ע\"כ", "לא", "פליגי", "אלא", "בחדשות", "וישנות", "אבל", "באשה", "לא", "פליגי", "שמע", "מינה", "מצות", "עשה", "שלא", "הזמן", "גרמא", "הוא", "וכל", "מצות", "עשה", "שאין", "הזמן", "גרמא", "נשים", "חייבות"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayBringIn (newOnes yehudaView : Bool) : Bool := !(newOnes && yehudaView)
abbrev womenObligated (positive timeBound : Bool) : Bool := positive && !timeBound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 3 = ["דברי", "ר\"מ", "ר'"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["ר'", "יהודה", "אוסר"]) else
  false

theorem textualCase (y n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 6 = ["ר'", "יהודה", "אוסר", "בחדשות", "ומתיר", "בישנות"]) ∧
    (mayBringIn true true = false ∧ mayBringIn false y = true ∧ mayBringIn n false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases n <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 8 = ["וכל", "מצות", "עשה", "שאין", "הזמן", "גרמא", "נשים", "חייבות"]) ∧
    (womenObligated true false = true ∧ womenObligated p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FoundPhylacteriesNewAndOld
