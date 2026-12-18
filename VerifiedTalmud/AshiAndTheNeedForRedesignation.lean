import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 63a:16. Take redesignation as the disputed prerequisite. The proposed obstacle occurs precisely when a change of purpose is necessary and an act outside does not effect that change. This accounts for the exemption report without assigning a specific premise to Rav Ashi. Even within the proposed two-premise explanation, effectiveness can arise with or without a requirement of redesignation. No function of that outcome alone determines whether a change was necessary. -/
namespace Talmud.AshiAndTheNeedForRedesignation
open Catalog

def words : List String := ["רב", "אשי", "מתני", "חייב", "כדאמרינן", "רב", "ירמיה", "מדפתי", "מתני", "פטור", "קסבר", "פסח", "בשאר", "ימות", "השנה", "בעי", "עקירה", "ועקירת", "חוץ", "לאו", "שמה", "עקירה", "ופליגא", "דרב", "חלקיה", "בר", "טובי"]

def effective (needed outsideCounts : Bool) := !needed || outsideCounts

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 5).take 3 = ["רב", "ירמיה", "מדפתי"]) else
  if p = «hilqiah-b-tobi» then decide ((words.drop 23).take 4 = ["דרב", "חלקיה", "בר", "טובי"]) else
  false

theorem textualCase (n o : Bool) :
    (participant «rav-yirmeyah-of-difti» = true ∧
     participant «hilqiah-b-tobi» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["רב", "אשי", "מתני", "חייב"] ∧
     (words.drop 5).take 5 = ["רב", "ירמיה", "מדפתי", "מתני", "פטור"] ∧
     (words.drop 15).take 7 = ["בעי", "עקירה", "ועקירת", "חוץ", "לאו", "שמה", "עקירה"]) ∧
    (effective n o = false ↔ n = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> cases o <;> decide

theorem consequence  :
    (participant «rav-yirmeyah-of-difti» = true ∧
     participant «hilqiah-b-tobi» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     (words.drop 2).take 3 = ["מתני", "חייב", "כדאמרינן"] ∧
     (words.drop 8).take 2 = ["מתני", "פטור"] ∧
     (words.drop 11).take 6 = ["פסח", "בשאר", "ימות", "השנה", "בעי", "עקירה"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ n o, f (effective n o) = n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true true).symm.trans (h false true); contradiction

end Talmud.AshiAndTheNeedForRedesignation
