import VerifiedTalmud.Catalog
/-! 11a:2–3. One loaf for each parasang. One who goes hungry in years of famine; the second flag marks going hungry. -/
namespace Talmud.BreadOnTheRoadAndFastingInFamine
open Catalog

def paragraph2 : List String := ["רב", "פפא", "כל", "פרסה", "ופרסה", "אכיל", "חדא", "ריפתא", "קסבר", "משום", "מעיינא"]
def paragraph3 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "כל", "המרעיב", "עצמו", "בשני", "רעבון", "ניצל", "ממיתה", "משונה", "שנאמר", "(איוב", "ה,", "כ)", "ברעב", "פדך", "ממות", "מרעב", "מיבעי", "ליה", "אלא", "הכי", "קאמר", "בשכר", "שמרעיב", "עצמו", "בשני", "רעבון", "ניצול", "ממיתה", "משונה"]

def words : List String := paragraph2 ++ paragraph3
abbrev loavesEaten (parasangs perParasang : Nat) : Nat := parasangs * perParasang
abbrev saved (famine starvesSelf : Bool) := famine && starvesSelf

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["רב", "פפא", "כל", "פרסה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 13).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 6 = ["כל", "פרסה", "ופרסה", "אכיל", "חדא", "ריפתא"]) ∧
    (loavesEaten 3 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 8 = ["כל", "המרעיב", "עצמו", "בשני", "רעבון", "ניצל", "ממיתה", "משונה"]) ∧
    (saved true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BreadOnTheRoadAndFastingInFamine
