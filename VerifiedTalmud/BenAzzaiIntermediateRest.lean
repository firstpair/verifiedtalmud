import VerifiedTalmud.Catalog
/-! 91b:3–5. Assume a qualifying origin and destination separated by the intermediate domain. Actual deposit interrupts the modeled transfer whichever view of passage is taken. Read the disagreement as whether mere passage counts as a rest. Only uninterrupted movement exposes that distinction. -/
namespace Talmud.BenAzzaiIntermediateRest
open Catalog

def paragraph3 : List String := ["מתני׳", "המוציא", "אוכלין", "ונתנן", "על", "האסקופה", "בין", "שחזר", "והוציאן", "בין", "שהוציאן", "אחר", "פטור", "מפני", "שלא", "עשה", "מלאכתו", "בבת", "אחת", "קופה", "שהיא", "מליאה", "פירות", "ונתנה", "על", "אסקופה", "החיצונה", "אע\"פ", "שרוב", "פירות", "מבחוץ", "פטור", "עד", "שיוציא", "את", "כל", "הקופה:"]
def paragraph4 : List String := ["גמ׳", "האי", "אסקופה", "מאי", "אילימא", "אסקופ'", "רה\"ר", "פטור", "הא", "קא", "מפיק", "מרה\"י", "לרה\"ר", "אלא", "אסקופה", "רה\"י", "בין", "שחזר", "והוציאן", "בין", "שהוציאן", "אחר", "פטור", "הא", "קא", "מפיק", "מרה\"י", "לרה\"ר"]
def paragraph5 : List String := ["אלא", "אסקופה", "כרמלית", "והא", "קמ\"ל", "טעמא", "דנח", "בכרמלית", "הא", "לא", "נח", "בכרמלית", "מיחייב", "מתני'", "דלא", "כבן", "עזאי", "דתניא", "המוציא", "מחנות", "לפלטיא", "דרך", "סטיו", "חייב", "ובן", "עזאי", "פוטר:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev singleTransfer (actualRest passageCounts : Bool) := !(actualRest || passageCounts)

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 81).take 1 = ["עזאי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 13).take 6 = ["מפני", "שלא", "עשה", "מלאכתו", "בבת", "אחת"] ∧
     (words.drop 70).take 3 = ["טעמא", "דנח", "בכרמלית"]) ∧
    (singleTransfer true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 83).take 9 = ["המוציא", "מחנות", "לפלטיא", "דרך", "סטיו", "חייב", "ובן", "עזאי", "פוטר:"]) ∧
    (singleTransfer r true ≠ singleTransfer r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BenAzzaiIntermediateRest
