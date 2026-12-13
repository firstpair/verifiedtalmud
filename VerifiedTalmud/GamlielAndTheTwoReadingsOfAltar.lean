import VerifiedTalmud.Catalog
/-! 83b:8–9. Within a shared requirement of altar suitability, the additional requirement of suitability for the fire changes the decision precisely for an altar item unsuited to the fire. Applying the same fire test in both branches of prior fitness gives the same disagreement with the broad test, whichever branch is chosen. -/
namespace Talmud.GamlielAndTheTwoReadingsOfAltar
open Catalog

def paragraph8 : List String := ["רבן", "גמליאל", "אומר", "כל", "הראוי", "כו':", "ורבי", "יהושע", "נמי", "הכתיב", "מזבח", "ההוא", "מיבעיא", "ליה", "מאי", "(טעמא)", "קאמר", "רחמנא", "כל", "הראוי", "למוקדה", "מקדש", "מזבח"]
def paragraph9 : List String := ["ואידך", "מזבח", "אחרינא", "כתיב", "ואידך", "חד", "להיכא", "דהיתה", "לה", "שעת", "הכושר", "וחד", "להיכא", "דלא", "היתה", "לה", "שעת", "הכושר"]

def words : List String := paragraph8 ++ paragraph9
def fit (broad altar fire : Bool) := altar && (broad || fire)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 0).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (a f : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 18).take 5 = ["כל", "הראוי", "למוקדה", "מקדש", "מזבח"] ∧
     (words.drop 0).take 5 = ["רבן", "גמליאל", "אומר", "כל", "הראוי"]) ∧
    (fit true a f ≠ fit false a f ↔ a = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> decide

theorem consequence (a f h : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 28).take 6 = ["חד", "להיכא", "דהיתה", "לה", "שעת", "הכושר"] ∧
     (words.drop 34).take 7 = ["וחד", "להיכא", "דלא", "היתה", "לה", "שעת", "הכושר"]) ∧
    (((fit false a f && h) || (fit false a f && !h)) ≠ fit true a f ↔ a = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases f <;> cases h <;> decide

end Talmud.GamlielAndTheTwoReadingsOfAltar
