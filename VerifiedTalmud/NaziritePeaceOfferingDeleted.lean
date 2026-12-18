import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14b:14–16. Anything that may be vowed or given freely; an offering that is neither may not. The flags are vowed and freewill. If the nazirite’s peace offering were vowable, as in Rabbi Meir’s baraita, it would already be covered and need no verse. Deleting “offerings of a nazirite” from the baraita leaves it uncovered, so the verse is needed. -/
namespace Talmud.NaziritePeaceOfferingDeleted
open Catalog

def paragraph14 : List String := ["א\"ל", "אביי", "ולימא", "מר", "שלמי", "פסח", "דאי", "שלמי", "נזיר", "נידר", "ונידב", "הוא"]
def paragraph15 : List String := ["דהתניא", "זה", "הכלל", "כל", "שהוא", "נידב", "ונידר", "קרב", "בבמת", "יחיד", "ושאינו", "נידב", "ונידר", "אינו", "קרב", "בבמת", "יחיד"]
def paragraph16 : List String := ["ותנן", "המנחות", "והנזירות", "קריבין", "בבמת", "יחיד", "דברי", "ר\"מ", "סמי", "מכאן", "נזירות"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev privateAltar (vowed freewill : Bool) : Bool := vowed || freewill
abbrev verseNeeded (alreadyCovered verseIncludes : Bool) : Bool := verseIncludes && !alreadyCovered

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["א\"ל", "אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 35).take 2 = ["דברי", "ר\"מ"]) else
  false

def earlier9 : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "(במדבר", "כט,", "לט)", "אלה", "תעשו", "לה'", "במועדיכם", "אלו", "חובות", "הבאות", "חובה", "ברגל"]

def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide (earlier9.take 4 = ["כי","אתא","רב","דימי"] ∧ (paragraph14.drop 3).take 1 = ["מר"]) else
  false

theorem textualCase (f : Bool) :
    (participant «rav-dimi» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 7 = ["כל", "שהוא", "נידב", "ונידר", "קרב", "בבמת", "יחיד"]) ∧
    (privateAltar true f = true ∧ privateAltar false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Bool) :
    (participant «rav-dimi» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 37).take 3 = ["סמי", "מכאן", "נזירות"]) ∧
    (verseNeeded true v = false ∧ verseNeeded false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.NaziritePeaceOfferingDeleted
