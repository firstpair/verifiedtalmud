import VerifiedTalmud.Catalog
/-! 35b:7. In the pure teruma case, Rabbi Ammi and Rabbi Assi offer two concerns without assignment. Exposure to impurity remains possible even if loss of the outer peel no longer damages teruma. Keep validity after taking separate from the reasons to refrain initially. The pure fruit meets both the permission and the property condition. -/
namespace Talmud.ThePureEtrogAfterTaking
open Catalog

def words : List String := ["ואם", "נטל", "כשרה", "למ\"ד", "מפני", "שאין", "בה", "היתר", "אכילה", "הרי", "יש", "בה", "היתר", "אכילה", "למ\"ד", "לפי", "שאין", "בה", "דין", "ממון", "הרי", "יש", "בה", "דין", "ממון:"]

def context35bp5 : List String := ["ושל", "תרומה", "טהורה", "לא", "יטול:", "פליגי", "בה", "ר'", "אמי", "ור'", "אסי", "חד", "אמר", "מפני", "שמכשירה", "וחד", "אמר", "מפני", "שמפסידה"]
def context35bp6 : List String := ["מאי", "בינייהו", "כגון", "שקרא", "עליה", "שם", "חוץ", "מקליפתה", "חיצונה", "למ\"ד", "מפני", "שמכשירה", "איכא", "למ\"ד", "מפני", "שמפסידה", "ליכא:"]
def initial (susceptibility peel : Bool) := !(susceptibility || peel)
def after (byFood edible propertyRight : Bool) := if byFood then edible else propertyRight
def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((context35bp5.drop 7).take 2 = ["ר'", "אמי"]) else
  if p = «rabbi-assi» then decide ((context35bp5.drop 9).take 2 = ["ור'", "אסי"]) else
  false

theorem textualCase (peel : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 0).take 3 = ["ואם", "נטל", "כשרה"]) ∧
    (((context35bp5.drop 11).take 8 = ["חד", "אמר", "מפני", "שמכשירה", "וחד", "אמר", "מפני", "שמפסידה"] ∧ (context35bp6.drop 2).take 7 = ["כגון", "שקרא", "עליה", "שם", "חוץ", "מקליפתה", "חיצונה"]) ∧ (initial true peel ≠ initial false peel ↔ peel = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases peel <;> decide

theorem consequence (food value : Bool) :
    ((words.drop 9).take 5 = ["הרי", "יש", "בה", "היתר", "אכילה"] ∧
     (words.drop 20).take 5 = ["הרי", "יש", "בה", "דין", "ממון:"]) ∧
    ((after true food value = true ∧ after false food value = true) ↔ food = true ∧ value = true) := by
  refine ⟨by decide, ?_⟩
  cases food <;> cases value <;> decide

end Talmud.ThePureEtrogAfterTaking
