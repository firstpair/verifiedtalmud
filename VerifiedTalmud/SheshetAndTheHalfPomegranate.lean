import VerifiedTalmud.Catalog
/-! 47a:17. Among the items compared, Rav Sheshet’s extension beyond vessels changes eligibility exactly for a complete, distinct object outside that class. For the two kinds of produce, neither half qualifies. Restoring a complete unit changes the broad test alone when the object is produce rather than a vessel. -/
namespace Talmud.SheshetAndTheHalfPomegranate
open Catalog

def words : List String := ["מאי", "טעמיה", "דרב", "ששת", "אמר", "קרא", "לקיים", "כל", "דבר", "לרב", "נחמן", "נמי", "הכתיב", "לקיים", "כל", "דבר", "ההוא", "לקיים", "כל", "דבר", "דנקנין", "במנעל", "ורב", "ששת", "נמי", "הכתיב", "נעלו", "אמר", "לך", "רב", "ששת", "מה", "נעלו", "דבר", "המסויים", "אף", "כל", "דבר", "המסויים", "לאפוקי", "חצי", "רמון", "וחצי", "אגוז", "דלא"]

def instrument (vessel whole : Bool) := vessel && whole
def marked (whole : Bool) := whole

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 2 = ["דרב", "ששת"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 9).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (v w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 31).take 8 = ["מה", "נעלו", "דבר", "המסויים", "אף", "כל", "דבר", "המסויים"]) ∧
    (instrument v w ≠ marked w ↔ v = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 39).take 6 = ["לאפוקי", "חצי", "רמון", "וחצי", "אגוז", "דלא"]) ∧
    (marked false ≠ marked true ∧ (instrument v false = instrument v true ↔ v = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SheshetAndTheHalfPomegranate
