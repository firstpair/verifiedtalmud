import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 93b:2–3. One derives from an offering where leaning is written in itself; the pilgrim’s offering learned its leaning from the gift offering. The first flag is that leaning is written for it; the second that it is itself derived. “According to the ordinance” teaches that it is like the gift offering. The tanna taught this before Rav Yitzḥak bar Abba; the catalog entry calls him Rabbi. -/
namespace Talmud.LeaningLearnedFromTheGiftOffering
open Catalog

def paragraph2 : List String := ["ולמאן", "דיליף", "מזקני", "עדה", "מאי", "טעמא", "לא", "יליף", "מעולת", "ראייה", "דנין", "מידי", "דכתיב", "ביה", "סמיכה", "בגופיה", "ממידי", "דכתיב", "ביה", "סמיכה", "בגופיה", "לאפוקי", "עולת", "ראייה", "דהיא", "גופה", "מעולת", "נדבה", "גמרה"]
def paragraph3 : List String := ["דתני", "תנא", "קמיה", "דרב", "יצחק", "בר", "אבא", "(ויקרא", "ט,", "טז)", "ויקרב", "את", "העולה", "ויעשה", "כמשפט", "כמשפט", "עולת", "נדבה", "לימד", "על", "עולת", "חובה", "שטעונה", "סמיכה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev canBeSource (writtenInItself derived : Bool) := writtenInItself && !derived
abbrev needsLeaning (voluntary learnedFromVoluntary : Bool) := voluntary || learnedFromVoluntary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-abba» then decide ((words.drop 31).take 5 = ["קמיה", "דרב", "יצחק", "בר", "אבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yitzhak-b-abba» = true ∧
     (words.drop 21).take 8 = ["לאפוקי", "עולת", "ראייה", "דהיא", "גופה", "מעולת", "נדבה", "גמרה"]) ∧
    (canBeSource w true = false ∧ canBeSource true false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yitzhak-b-abba» = true ∧
     (words.drop 44).take 8 = ["כמשפט", "עולת", "נדבה", "לימד", "על", "עולת", "חובה", "שטעונה"]) ∧
    (needsLeaning false true = true ∧ needsLeaning v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LeaningLearnedFromTheGiftOffering
