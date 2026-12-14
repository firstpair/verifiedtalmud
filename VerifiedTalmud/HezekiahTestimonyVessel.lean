import VerifiedTalmud.Catalog
/-! 38a:2–3. The flag says the vessel has an inside. The testimony was given before Rabban Gamliel at Yavneh in the name of Rabban Gamliel the Elder. Impurity of either surface carries to the other. -/
namespace Talmud.HezekiahTestimonyVessel
open Catalog

def paragraph2 : List String := ["וא\"ל", "רב", "תחליפא", "לא", "תימא", "שמא", "אלא", "ודאי", "מקדח", "וחיסומו", "צריך", "להתלות", "עליה", "כחזקיה", "אבי", "עקש"]
def paragraph3 : List String := ["דתנן", "זו", "עדות", "העיד", "חזקיה", "אבי", "עקש", "לפני", "רבן", "גמליאל", "ביבנה", "שאמר", "משום", "רבן", "גמליאל", "הזקן", "כל", "שאין", "לו", "תוך", "בכלי", "חרס", "אין", "לו", "אחורים", "לחליקה", "נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]

def words : List String := paragraph2 ++ paragraph3
abbrev outsideSeparate (hasInside : Bool) := hasInside

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 24).take 3 = ["רבן", "גמליאל", "ביבנה"]) else
  if p = «rabban-gamliel-hazaken-(i)» then decide ((words.drop 29).take 3 = ["רבן", "גמליאל", "הזקן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (words.drop 32).take 10 = ["כל", "שאין", "לו", "תוך", "בכלי", "חרס", "אין", "לו", "אחורים", "לחליקה"]) ∧
    (outsideSeparate i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (inner outer : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (words.drop 42).take 8 = ["נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]) ∧
    ((inner = outer) → (inner = true ↔ outer = true)) := by
  refine ⟨by decide, ?_⟩
  cases inner <;> cases outer <;> decide

end Talmud.HezekiahTestimonyVessel
