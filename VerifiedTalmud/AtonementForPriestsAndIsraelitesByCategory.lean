import VerifiedTalmud.Catalog
/-! 92a:12–15. Use Aaron’s bull for the priestly blood rite. Sanctuary includes its consecrated foods. Other offenses use confession. Compare the rite used, holding the offense category fixed. Both groups receive atonement. -/
namespace Talmud.AtonementForPriestsAndIsraelitesByCategory
open Catalog

def paragraph12 : List String := ["ור'", "שמעון", "הא", "ודאי", "הושוו", "אין", "הושוו", "דבני", "כפרה", "נינהו", "מיהו", "כל", "חד", "וחד", "מכפר", "בדנפשיה"]
def paragraph13 : List String := ["לרבי", "יהודה", "טומאת", "מקדש", "וקדשיו", "ישראל", "מכפרי", "בדם", "שעיר", "הנעשה", "בפנים", "וכהנים", "בפר", "של", "אהרן", "בשאר", "עבירות", "אלו", "ואלו", "מכפרי", "בוידוי", "שעיר", "המשתלח", "ולרבי", "שמעון", "בשאר", "עבירות", "נמי", "כהנים", "בוידוי", "דפר", "מתכפרי"]
def paragraph14 : List String := ["כדקתני", "אחד", "ישראל", "ואחד", "כהנים", "ואחד", "כהן", "משיח", "מה", "בין", "ישראל", "לכהנים", "ולכהן", "משיח", "אלא", "שדם", "הפר", "מכפר", "על", "הכהנים", "על", "טומאת", "מקדש", "וקדשיו", "[זו", "דברי", "ר'", "יהודה]"]
def paragraph15 : List String := ["ור'", "שמעון", "אומר", "כשם", "שדם", "השעיר", "הנעשה", "בפנים", "מכפר", "על", "ישראל", "כך", "דם", "הפר", "מכפר", "על", "הכהנים", "כשם", "שוידויו", "של", "שעיר", "המשתלח", "מכפר", "על", "ישראל", "כך", "וידויו", "של", "פר", "מכפר", "על", "הכהנים"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
inductive Rite where | goatBlood | bullBlood | goatConfession | bullConfession deriving DecidableEq
abbrev rite (shimon priest sanctuary : Bool) : Rite := if sanctuary then (if priest then .bullBlood else .goatBlood) else if shimon && priest then .bullConfession else .goatConfession
abbrev teachers := («rabbi-yehudah-b-ilai»,«shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["לרבי", "יהודה"]) else
  if p = «aaron» then decide ((words.drop 30).take 1 = ["אהרן"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 16).take 5 = ["לרבי", "יהודה", "טומאת", "מקדש", "וקדשיו"] ∧
     (words.drop 27).take 4 = ["וכהנים", "בפר", "של", "אהרן"] ∧
     (words.drop 39).take 9 = ["ולרבי", "שמעון", "בשאר", "עבירות", "נמי", "כהנים", "בוידוי", "דפר", "מתכפרי"]) ∧
    (teachers = («rabbi-yehudah-b-ilai»,«shimon-bar-yochai») ∧ «aaron» ≠ «rabbi-yehudah-b-ilai» ∧ (rite true p s ≠ rite false p s ↔ p = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 79).take 14 = ["כשם", "שדם", "השעיר", "הנעשה", "בפנים", "מכפר", "על", "ישראל", "כך", "דם", "הפר", "מכפר", "על", "הכהנים"] ∧
     (words.drop 101).take 7 = ["כך", "וידויו", "של", "פר", "מכפר", "על", "הכהנים"]) ∧
    ((rite r true true ≠ rite r false true ∧ rite r true false ≠ rite r false false) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AtonementForPriestsAndIsraelitesByCategory
