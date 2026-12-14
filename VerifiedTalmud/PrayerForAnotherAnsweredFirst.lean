import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92a:15–16. Record the biblical figure each sage cites. Rava cites Abraham’s prayer for the house of Avimelekh, followed by the remembering of Sarah. -/
namespace Talmud.PrayerForAnotherAnsweredFirst
open Catalog

def paragraph15 : List String := ["א\"ל", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמור", "רבנן", "כל", "המבקש", "רחמים", "על", "חבירו", "והוא", "צריך", "לאותו", "דבר", "הוא", "נענה", "תחילה", "א\"ל", "דכתיב", "(איוב", "מב,", "י)", "וה'", "שב", "את", "שבות", "איוב", "בהתפללו", "בעד", "רעהו"]
def paragraph16 : List String := ["אמר", "ליה", "את", "אמרת", "מהתם", "ואנא", "אמינא", "מהכא", "(בראשית", "כ,", "יז)", "ויתפלל", "אברהם", "אל", "האלהים", "וירפא", "אלהים", "את", "אבימלך", "ואת", "אשתו", "ואמהותיו", "[וגו']", "וכתיב", "(בראשית", "כא,", "א)", "וה'", "פקד", "את", "שרה", "כאשר", "אמר", "וגו'", "כאשר", "אמר", "אברהם", "אל", "אבימלך"]

def words : List String := paragraph15 ++ paragraph16
abbrev proof (p : Person) : Person := if p = «rabbah-b-mari» then «job-of-uz» else «abraham»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 2).take 3 = ["לרבה", "בר", "מרי"]) else
  if p = «job-of-uz» then decide ((words.drop 31).take 1 = ["איוב"]) else
  if p = «abraham» then decide ((words.drop 47).take 1 = ["אברהם"]) else
  if p = «sarah» then decide ((words.drop 65).take 1 = ["שרה"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 27).take 8 = ["וה'", "שב", "את", "שבות", "איוב", "בהתפללו", "בעד", "רעהו"]) ∧
    (proof «rabbah-b-mari» = «job-of-uz») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     (words.drop 40).take 3 = ["ואנא", "אמינא", "מהכא"] ∧
     (words.drop 46).take 4 = ["ויתפלל", "אברהם", "אל", "האלהים"] ∧
     (words.drop 62).take 4 = ["וה'", "פקד", "את", "שרה"]) ∧
    (proof «rava» = «abraham» ∧ proof «rava» ≠ proof «rabbah-b-mari») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayerForAnotherAnsweredFirst
