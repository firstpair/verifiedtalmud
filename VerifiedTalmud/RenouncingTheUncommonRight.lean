import VerifiedTalmud.Catalog
/-! 83b:4–5. The first flag says the right is already in hand, the second that it is commonly realized. A cucumber now is better than a gourd later: produce is his in hand, so he did not give it up. Death is common and sale is not; a person gives up a right to the uncommon, not to the common, so inheritance is kept and only the right to block her sale is given up. Rav Ashi reads “your property” as excluding its produce and inheritance after death. -/
namespace Talmud.RenouncingTheUncommonRight
open Catalog

def paragraph4 : List String := ["ואימא", "מפירי", "אמר", "אביי", "בוצינא", "טב", "מקרא"]
def paragraph5 : List String := ["ואימא", "מירושה", "אמר", "אביי", "מיתה", "שכיחא", "מכירה", "לא", "שכיחא", "וכי", "מסליק", "איניש", "נפשיה", "ממילתא", "דלא", "שכיחא", "ממילתא", "דשכיחא", "לא", "מסליק", "איניש", "נפשיה", "רב", "אשי", "אמר", "בנכסייך", "ולא", "בפירותיהן", "בנכסייך", "ולא", "לאחר", "מיתה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev keeps (inHand common : Bool) : Bool := inHand || common

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["אמר", "אביי"]) else
  if p = «rav-ashi» then decide ((words.drop 29).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 3 = ["בוצינא", "טב", "מקרא"]) ∧
    (keeps true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 5 = ["מיתה", "שכיחא", "מכירה", "לא", "שכיחא"]) ∧
    (keeps false true = true ∧ (keeps h c = false ↔ h = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases c <;> decide

end Talmud.RenouncingTheUncommonRight
