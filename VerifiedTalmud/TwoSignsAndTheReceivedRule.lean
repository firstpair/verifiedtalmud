import VerifiedTalmud.Catalog
/-! 16a:10–11. Use false for chewing the cud and true for the divided hoof. The first phrase remains assigned to the substitute of a disqualified consecrated animal. Follow this stage of the argument. The hoof phrase shifts from the five sin offerings to a substitute for a guilt offering. -/
namespace Talmud.TwoSignsAndTheReceivedRule
open Catalog

def paragraph10 : List String := ["תניא", "כוותיה", "דרב", "נחמן", "מנין", "לתמורת", "פסולי", "המוקדשין", "שמתה", "תלמוד", "לומר", "(ויקרא", "יא,", "ד)", "ממעלי", "הגרה", "טמא", "האי", "מיבעי", "ליה", "לחמש", "חטאות", "מתות", "ההוא", "(ויקרא", "יא,", "ד)", "ממפריסי", "הפרסה", "טמא", "נפקא"]
def paragraph11 : List String := ["תניא", "נמי", "הכי", "מנין", "לחמש", "חטאות", "מתות", "תלמוד", "לומר", "ממפריסי", "הפרסה", "טמא", "חמש", "חטאות", "מתות", "הילכתא", "גמירי", "לה", "אלא", "כי", "אתא", "קרא", "לתמורת", "אשם"]

def words : List String := paragraph10 ++ paragraph11
inductive Subject where | disqualifiedSub | five | guiltSub deriving DecidableEq
open Subject
abbrev assign (received hoof : Bool) := if hoof then (if received then guiltSub else five) else disqualifiedSub

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 14).take 3 = ["ממעלי", "הגרה", "טמא"] ∧
     (words.drop 23).take 8 = ["ההוא", "(ויקרא", "יא,", "ד)", "ממפריסי", "הפרסה", "טמא", "נפקא"]) ∧
    (assign r false = disqualifiedSub ∧ assign r false ≠ assign r true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 43).take 12 = ["חמש", "חטאות", "מתות", "הילכתא", "גמירי", "לה", "אלא", "כי", "אתא", "קרא", "לתמורת", "אשם"]) ∧
    ((assign true h ≠ assign false h ↔ h = true) ∧ assign true true = guiltSub) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoSignsAndTheReceivedRule
