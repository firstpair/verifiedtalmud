import VerifiedTalmud.Catalog
/-! 135a:22–25. Follow the identification in the immediately preceding ConsecratedFleeceAndPartners. Test the link between grain and shearing. Compare the interpretive routes alone. Both readings exclude the stated partnership. -/
namespace Talmud.FirstShearingAndTheConnectingConjunction
open Catalog

def paragraph22 : List String := ["ורבנן", "למעוטי", "שותפות", "עובד", "כוכבים", "ור'", "אלעאי", "שותפות", "עובד", "כוכבים", "מנא", "ליה"]
def paragraph23 : List String := ["נפקא", "ליה", "מרישא", "דקרא", "(דברים", "יח,", "ד)", "ראשית", "דגנך", "ולא", "שותפות", "עובד", "כוכבים"]
def paragraph24 : List String := ["ורבנן", "ראשית", "(הגז)", "הפסיק", "הענין"]
def paragraph25 : List String := ["ור'", "אלעאי", "וי\"ו", "הדר", "ערביה"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25
abbrev carries (breakTerm conjunction : Bool) := !breakTerm || conjunction
abbrev reader := «rabbi-ilai-(i)»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 6).take 1 = ["אלעאי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 5).take 7 = ["ור'", "אלעאי", "שותפות", "עובד", "כוכבים", "מנא", "ליה"] ∧
     (words.drop 19).take 6 = ["ראשית", "דגנך", "ולא", "שותפות", "עובד", "כוכבים"] ∧
     (words.drop 32).take 3 = ["וי\"ו", "הדר", "ערביה"]) ∧
    (reader = «rabbi-ilai-(i)» ∧ (carries true c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 25).take 5 = ["ורבנן", "ראשית", "(הגז)", "הפסיק", "הענין"] ∧
     (words.drop 33).take 2 = ["הדר", "ערביה"]) ∧
    (carries b true ≠ carries b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FirstShearingAndTheConnectingConjunction
