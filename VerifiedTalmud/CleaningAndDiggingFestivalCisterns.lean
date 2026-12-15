import VerifiedTalmud.Catalog
/-! 5a:7–9. Combine the positive and negative clauses for cleaning existing private cisterns. Encode the proposed reading with the preceding limitation on digging for an unneeded public cistern. Treat the two needs independently. -/
namespace Talmud.CleaningAndDiggingFestivalCisterns
open Catalog

def paragraph7 : List String := ["אלא", "קשיא", "הך", "קמייתא", "תריץ", "הכי", "חוטטין", "בורות", "של", "יחיד", "בשיחיד", "צריך", "להם", "ואין", "צריך", "לומר", "בשל", "רבים", "כשרבים", "צריכין", "להם", "דאפילו", "חפירה", "מותר"]
def paragraph8 : List String := ["ואין", "חופרין", "בורות", "שיחין", "ומערות", "של", "רבים", "בשאין", "רבים", "צריכין", "להם", "ואין", "צריך", "לומר", "של", "יחיד", "דכי", "אין", "יחיד", "צריך", "להם", "אפילו", "חטיטה", "נמי", "אסור"]
def paragraph9 : List String := ["אמר", "רב", "אשי", "מתניתין", "נמי", "דיקא", "דקתני", "עושין", "כל", "צורכי", "רבים", "כל", "לאתויי", "מאי", "לאו", "לאתויי", "חפירה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev privateCleaning (needed : Bool) := needed
abbrev publicDigging (needed : Bool) := needed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 50).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 7 = ["חוטטין", "בורות", "של", "יחיד", "בשיחיד", "צריך", "להם"] ∧
     (words.drop 40).take 9 = ["דכי", "אין", "יחיד", "צריך", "להם", "אפילו", "חטיטה", "נמי", "אסור"]) ∧
    (privateCleaning n = false ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p i : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 49).take 3 = ["אמר", "רב", "אשי"] ∧
     (words.drop 56).take 4 = ["עושין", "כל", "צורכי", "רבים"] ∧
     (words.drop 63).take 3 = ["לאו", "לאתויי", "חפירה"]) ∧
    (publicDigging p = true ∧ privateCleaning i = false ↔ p = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.CleaningAndDiggingFestivalCisterns
