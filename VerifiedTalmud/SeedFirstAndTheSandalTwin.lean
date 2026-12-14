import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25b:16–18. The flags mark which partner emitted seed first; the woman first gives a male, the man first a female. Both may have emitted seed at once, so the twin may be male and the sandal fetus female. -/
namespace Talmud.SeedFirstAndTheSandalTwin
open Catalog

def paragraph16 : List String := ["אי", "דאתילידא", "נקבה", "בהדיה", "ה\"נ", "הכא", "במאי", "עסקינן", "דאתיליד", "זכר", "בהדיה"]
def paragraph17 : List String := ["מהו", "דתימא", "הואיל", "ואמר", "רב", "יצחק", "בר", "אמי", "אשה", "מזרעת", "תחילה", "יולדת", "זכר", "איש", "מזריע", "תחלה", "יולדת", "נקבה", "מדהא", "זכר", "הא", "נמי", "זכר"]
def paragraph18 : List String := ["קמ\"ל", "אימא", "שניהם", "הזריעו", "בבת", "אחת", "האי", "זכר", "והאי", "נקבה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev maleChild (womanFirst manFirst : Bool) : Bool := womanFirst && !manFirst
abbrev bothSexes (womanFirst manFirst : Bool) : Bool := womanFirst && manFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-ami» then decide ((words.drop 15).take 4 = ["רב", "יצחק", "בר", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yitzhak-b-ami» = true ∧
     (words.drop 19).take 5 = ["אשה", "מזרעת", "תחילה", "יולדת", "זכר"]) ∧
    (maleChild true false = true ∧ maleChild false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-ami» = true ∧
     (words.drop 36).take 4 = ["שניהם", "הזריעו", "בבת", "אחת"]) ∧
    (bothSexes true true = true ∧ maleChild true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeedFirstAndTheSandalTwin
