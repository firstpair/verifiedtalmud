import VerifiedTalmud.Catalog
/-! 25b:16–19. A true flag marks a sin for which an offering is due. Abaye derives the limit from the opening of the verse. A true flag marks a sin known to the sinner. The model covers only the provisional guilt offering case of this derivation. -/
namespace Talmud.UnknownSinAtonement
open Catalog

def paragraph16 : List String := ["אלא", "אמר", "אביי", "מרישיה", "דקרא", "והתודה", "עליו", "את", "כל", "עונות", "בני", "ישראל", "ותניא", "עונות", "אלו", "זדונות", "וכן", "הוא", "אומר", "(במדבר", "טו,", "לא)", "עונה", "בה"]
def paragraph17 : List String := ["ואת", "כל", "פשעיהם", "לכל", "חטאתם", "כל", "למה", "לי", "לאקשויי", "לפשעים", "מה", "פשעים", "דלאו", "בני", "קרבן", "אף", "חטאים", "דלאו", "בני", "קרבן", "אבל", "חטאים", "דבני", "קרבן", "נינהו", "לא", "מכפר:"]
def paragraph18 : List String := ["חייבי", "אשמות", "תלויין", "כו':", "מנהני", "מילי", "א\"ר", "אלעזר", "אמר", "קרא", "(ויקרא", "טז,", "ל)", "מכל", "חטאתיכם", "לפני", "ה'", "וגו'", "חטא", "שאין", "מכיר", "בו", "אלא", "המקום", "יום", "הכפורים", "מכפר"]
def paragraph19 : List String := ["אמר", "רב", "תחליפא", "אבוה", "דרב", "הונא", "בר", "תחליפא", "משמיה", "דרבא", "קדמייתא", "נמי", "לא", "תיתי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev confessionCovers (offeringDue : Bool) := !offeringDue
abbrev dayAtones (known : Bool) := !known

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 86).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 3 = ["עונות", "אלו", "זדונות"] ∧
     (words.drop 34).take 10 = ["מה", "פשעים", "דלאו", "בני", "קרבן", "אף", "חטאים", "דלאו", "בני", "קרבן"]) ∧
    (confessionCovers o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 69).take 9 = ["חטא", "שאין", "מכיר", "בו", "אלא", "המקום", "יום", "הכפורים", "מכפר"]) ∧
    (dayAtones k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.UnknownSinAtonement
