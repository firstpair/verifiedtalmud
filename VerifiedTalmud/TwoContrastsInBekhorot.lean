import VerifiedTalmud.Catalog
/-! 56b:6–10. Restrict the model to Abaye’s two cases. His lineage argument controls lashes under this verse. Exclusion of the payment from the altar goes in the opposite direction. Limit the comparison to the mishna’s paired cases. The exclusion is transferred from firstborn to animal tithe because firstborn status extends to partners. Recombination after division leaves the surcharge and no animal tithe. -/
namespace Talmud.TwoContrastsInBekhorot
open Catalog

def paragraph6 : List String := ["וכהן", "הבא", "עליה", "אינו", "לוקה", "משום", "(ויקרא", "כא,", "טו)", "לא", "יחלל", "זרעו", "דלא", "יחלל", "זרעו", "אמר", "רחמנא", "והאי", "לאו", "זרעיה", "הוא:"]
def paragraph7 : List String := ["מתני׳", "האחין", "והשותפין", "שחייבין", "בקלבון", "פטורין", "ממעשר", "בהמה", "חייבין", "במעשר", "בהמה", "פטורין", "מן", "הקלבון"]
def paragraph8 : List String := ["קנו", "מתפיסת", "הבית", "חייבין", "ואם", "לאו", "פטורין", "חלקו", "חזרו", "ונשתתפו", "חייבין", "בקלבון", "ופטורין", "ממעשר", "בהמה:"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "(שמות", "יג,", "יב)", "יהיה", "לך", "ולא", "של", "שותפות", "יכול", "אפילו", "קנו", "בתפיסת", "הבית", "ת\"ל", "יהיה"]
def paragraph10 : List String := ["והאי", "בבכור", "כתיב", "אם", "אינו", "ענין", "לבכור", "דהא", "איתיה", "בשותפות", "דכתיב", "(דברים", "יב,", "ו)", "ובכורות", "בקרכם", "וצאנכם", "תנהו", "ענין", "למעשר", "בהמה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context56bp3 : List String := ["כדאביי", "דאמר", "אביי", "זונה", "כותית", "אתננה", "אסור", "וכהן", "הבא", "עליה", "אינו", "לוקה", "משום", "לא", "יחלל", "זרעו", "זונה", "ישראלית", "אתננה", "מותר", "וכהן", "הבא", "עליה", "לוקה", "משום", "לא", "יחלל", "זרעו"]
def outcomes (seed : Bool) := (!seed, seed)
def household (estate divided : Bool) := estate && !divided
def titheAndFee (estate divided : Bool) := (household estate divided, !household estate divided)
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context56bp3.drop 1).take 2 = ["דאמר", "אביי"]) else
  false

theorem textualCase (seed : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["וכהן", "הבא", "עליה", "אינו", "לוקה"] ∧
     (words.drop 12).take 9 = ["דלא", "יחלל", "זרעו", "אמר", "רחמנא", "והאי", "לאו", "זרעיה", "הוא:"]) ∧
    (((context56bp3.drop 3).take 4 = ["זונה", "כותית", "אתננה", "אסור"] ∧ (context56bp3.drop 16).take 8 = ["זונה", "ישראלית", "אתננה", "מותר", "וכהן", "הבא", "עליה", "לוקה"]) ∧ ((outcomes seed).1 = true ↔ (outcomes seed).2 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases seed <;> decide

theorem consequence (estate divided : Bool) :
    ((words.drop 24).take 5 = ["שחייבין", "בקלבון", "פטורין", "ממעשר", "בהמה"] ∧
     (words.drop 35).take 4 = ["קנו", "מתפיסת", "הבית", "חייבין"] ∧
     (words.drop 42).take 8 = ["חלקו", "חזרו", "ונשתתפו", "חייבין", "בקלבון", "ופטורין", "ממעשר", "בהמה:"] ∧
     (words.drop 55).take 5 = ["יהיה", "לך", "ולא", "של", "שותפות"] ∧
     (words.drop 84).take 4 = ["תנהו", "ענין", "למעשר", "בהמה"]) ∧
    (titheAndFee estate divided = (true, false) ↔ estate = true ∧ divided = false) := by
  refine ⟨by decide, ?_⟩
  cases estate <;> cases divided <;> decide

end Talmud.TwoContrastsInBekhorot
