import VerifiedTalmud.Catalog
/-! 128a:10–11. Before his retraction he held that slaughter had already made it susceptible. Endives rinsed for an animal and then designated for people need a second contact with liquid; Rabbi Akiva comes to teach the fat the same way, as Rabbi Yehuda holds. -/
namespace Talmud.AkivaRetractsOnVillageFat
open Catalog

def paragraph10 : List String := ["דתנן", "אמר", "ר'", "יהודה", "כך", "היה", "רבי", "עקיבא", "שונה", "חלב", "שחוטה", "בכפרים", "צריך", "מחשבה", "ואין", "צריך", "הכשר", "שכבר", "הוכשר", "בשחיטה"]
def paragraph11 : List String := ["אמרתי", "לפניו", "למדתנו", "רבינו", "עולשין", "שלקטן", "והדיחן", "לבהמה", "ונמלך", "עליהן", "לאדם", "צריכות", "הכשר", "שני", "וחזר", "רבי", "עקיבא", "להיות", "שונה", "כרבי", "יהודה"]

def words : List String := paragraph10 ++ paragraph11
abbrev fatNeedsContact (retracted slaughtered : Bool) := retracted && slaughtered
abbrev needsSecondContact (rinsedForAnimal reconsideredForMan : Bool) := rinsedForAnimal && reconsideredForMan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["יהודה", "כך"]) else
  if p = «rabbi-akiva» then decide ((words.drop 7).take 2 = ["עקיבא", "שונה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 8 = ["חלב", "שחוטה", "בכפרים", "צריך", "מחשבה", "ואין", "צריך", "הכשר"]) ∧
    (fatNeedsContact false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 10 = ["עולשין", "שלקטן", "והדיחן", "לבהמה", "ונמלך", "עליהן", "לאדם", "צריכות", "הכשר", "שני"] ∧
     (words.drop 34).take 7 = ["וחזר", "רבי", "עקיבא", "להיות", "שונה", "כרבי", "יהודה"]) ∧
    (needsSecondContact true true = true ∧ fatNeedsContact true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaRetractsOnVillageFat
