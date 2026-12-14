import VerifiedTalmud.Catalog
/-! 19b:7–9. The second flag selects Rabbi Yosei’s view. The mishna follows Rabbi Yosei, so the deaf reader’s reading is invalid even after the fact. -/
namespace Talmud.DeafReaderOfTheMegilla
open Catalog

def paragraph7 : List String := ["גמ׳", "מאן", "תנא", "חרש", "דיעבד", "נמי", "לא", "אמר", "רב", "מתנה", "ר'", "יוסי", "היא", "דתנן", "הקורא", "את", "שמע", "ולא", "השמיע", "לאזנו", "יצא", "רבי", "יוסי", "אומר", "לא", "יצא"]
def paragraph8 : List String := ["וממאי", "דרבי", "יוסי", "היא", "ודיעבד", "נמי", "לא", "דלמא", "רבי", "יהודה", "היא", "ולכתחלה", "הוא", "דלא", "הא", "דיעבד", "שפיר", "דמי"]
def paragraph9 : List String := ["לא", "סלקא", "דעתך", "דקתני", "חרש", "דומיא", "דשוטה", "וקטן", "מה", "שוטה", "וקטן", "דיעבד", "נמי", "לא", "אף", "חרש", "דיעבד", "נמי", "לא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev valid (heard yoseView afterTheFact : Bool) := heard || (!yoseView && afterTheFact)

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 7).take 3 = ["אמר", "רב", "מתנה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 21).take 5 = ["רבי", "יוסי", "אומר", "לא", "יצא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 4 = ["דלמא", "רבי", "יהודה", "היא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 12 = ["הקורא", "את", "שמע", "ולא", "השמיע", "לאזנו", "יצא", "רבי", "יוסי", "אומר", "לא", "יצא"]) ∧
    (valid false y true = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 52).take 11 = ["מה", "שוטה", "וקטן", "דיעבד", "נמי", "לא", "אף", "חרש", "דיעבד", "נמי", "לא"]) ∧
    (valid false true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DeafReaderOfTheMegilla
