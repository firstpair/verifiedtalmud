import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 37a:11–12. Ziva caused him seven days, so it negates seven; a seminal emission caused one day, so it negates one. The difference is six. The flags mark that the emission causes the status and that it imparts impurity. Only what causes the status negates the count, whether or not it imparts impurity, which settles Rava’s dilemma. -/
namespace Talmud.WhatZivaCausesItNegates
open Catalog

def paragraph11 : List String := ["ת\"ש", "דתני", "אבוה", "דרבי", "אבין", "מה", "גרם", "לו", "זובו", "שבעה", "לפיכך", "סותר", "שבעה", "מה", "גרם", "לו", "קריו", "יום", "אחד", "לפיכך", "סותר", "יום", "אחד"]
def paragraph12 : List String := ["מאי", "שבעה", "אילימא", "דמטמא", "שבעה", "האי", "מה", "זובו", "טמא", "שבעה", "מבעי", "ליה", "אלא", "לאו", "דבר", "הגורם", "סותר", "דבר", "שאינו", "גורם", "אינו", "סותר", "ש\"מ"]

def words : List String := paragraph11 ++ paragraph12
abbrev negatedDays (causedDays : Nat) : Nat := causedDays
abbrev negates (causes imparts : Bool) : Bool := causes

def inPassage (p : Person) : Bool :=
  if p = «father-of-rabbi-avin» then decide ((words.drop 2).take 3 = ["אבוה", "דרבי", "אבין"]) else
  false

theorem textualCase (z k : Nat) :
    (inPassage «father-of-rabbi-avin» = true ∧
     (words.drop 5).take 8 = ["מה", "גרם", "לו", "זובו", "שבעה", "לפיכך", "סותר", "שבעה"]) ∧
    (z = 7 → k = 1 → negatedDays z - negatedDays k = 6) := by
  refine ⟨by decide, ?_⟩
  unfold negatedDays
  omega

theorem consequence (c i : Bool) :
    (inPassage «father-of-rabbi-avin» = true ∧
     (words.drop 35).take 10 = ["אלא", "לאו", "דבר", "הגורם", "סותר", "דבר", "שאינו", "גורם", "אינו", "סותר"]) ∧
    (negates c i = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.WhatZivaCausesItNegates
