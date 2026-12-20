import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74a:1. Read Tzadok’s anecdote as a positive example. A prohibition on all grills would conflict with the instruction by Rabban Gamliel regardless of which kind of grill was used. Use the explanation at Pesachim 75a. The permission must be included and the grill in the story must be perforated. The transmitted Mishnah and the expansion are quoted separately. -/
namespace Talmud.TheOpeningsInTheGrill
open Catalog

def words : List String := ["מתני׳", "כיצד", "צולין", "את", "הפסח", "מביאין", "שפוד", "של", "רמון", "ותוחבו", "לתוך", "פיו", "עד", "בית", "נקובתו", "ונותן", "את", "כרעיו", "ואת", "בני", "מעיו", "לתוכו", "דברי", "ר'", "יוסי", "הגלילי", "ר\"ע", "אומר", "כמין", "בישול", "הוא", "זה", "אלא", "תולין", "חוצה", "לו", "אין", "צולין", "את", "הפסח", "לא", "על", "השפוד", "ולא", "על", "האסכלא", "א\"ר", "צדוק", "מעשה", "בר\"ג", "שאמר", "לטבי", "עבדו", "צא", "וצלה", "לנו", "את", "הפסח", "על", "האסכלא:"]
def context75ap2 : List String := ["אין", "צולין", "את", "הפסח", "וכו':", "מעשה", "לסתור", "חסורי", "מיחסרא", "והכי", "קתני", "ואם", "אסכלא", "מנוקבת", "מותר", "ואמר", "רבי", "צדוק", "מעשה", "בר\"ג", "שאמר", "לטבי", "עבדו", "צא", "וצלה", "לנו", "את", "הפסח", "על", "האסכלא", "מנוקבת"]


def grant (qualified perforated : Bool) := qualified && perforated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tzadok-grill» then decide ((words.drop 47).take 1 = ["צדוק"]) else
  if p = «rabban-gamliel» then decide ((words.drop 49).take 1 = ["בר\"ג"]) else
  if p = «tavi» then decide ((words.drop 51).take 2 = ["לטבי", "עבדו"]) else
  false

theorem unqualifiedRule (p : Bool) :
    (inPassage «rabbi-tzadok-grill» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «tavi» = true ∧
     (words.drop 36).take 10 = ["אין", "צולין", "את", "הפסח", "לא", "על", "השפוד", "ולא", "על", "האסכלא"] ∧
     (words.drop 47).take 13 = ["צדוק", "מעשה", "בר\"ג", "שאמר", "לטבי", "עבדו", "צא", "וצלה", "לנו", "את", "הפסח", "על", "האסכלא:"]) ∧
    (grant false p ≠ true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem qualifiedRule (q p : Bool) :
    (inPassage «rabbi-tzadok-grill» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «tavi» = true ∧
     (context75ap2.drop 11).take 4 = ["ואם", "אסכלא", "מנוקבת", "מותר"] ∧
     (context75ap2.drop 28).take 3 = ["על", "האסכלא", "מנוקבת"] ∧
     (words.drop 53).take 7 = ["צא", "וצלה", "לנו", "את", "הפסח", "על", "האסכלא:"]) ∧
    (grant q p = true ↔ q = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases p <;> decide

end Talmud.TheOpeningsInTheGrill
