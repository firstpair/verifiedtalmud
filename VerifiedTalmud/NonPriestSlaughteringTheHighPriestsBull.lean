import VerifiedTalmud.Catalog
/-! 33b:7–8. The first flag marks slaughter by a non-priest, the second the High Priest’s bull of Yom Kippur. Following the view that a non-priest disqualifies that bull, his slaughter is a forbidden service. The first flag marks a prohibition, the second a sin-offering. The tanna counts prohibitions, even those that bring no offering, to determine burial among the wicked. -/
namespace Talmud.NonPriestSlaughteringTheHighPriestsBull
open Catalog

def paragraph7 : List String := ["אמר", "רב", "אחא", "בר", "יעקב", "בשחיטת", "פרו", "של", "כהן", "גדול", "וכדברי", "האומר", "שחיטת", "פרו", "של", "כהן", "גדול", "בזר", "פסולה", "אי", "הכי", "מאי", "איריא", "זר", "אפילו", "כהן", "הדיוט", "נמי", "שזר", "אצלו", "קאמר"]
def paragraph8 : List String := ["מתקיף", "לה", "רב", "אשי", "מידי", "חטאות", "קתני", "או", "לאוי", "קתני", "אלא", "איסורי", "בעלמא", "קא", "חשיב", "למאי", "נפקא", "מינה", "לקוברו", "בין", "רשעים", "גמורים:"]

def words : List String := paragraph7 ++ paragraph8
abbrev slaughterValid (byNonPriest highPriestBull : Bool) : Bool := !(byNonPriest && highPriestBull)
abbrev counted (prohibition sinOffering : Bool) : Bool := prohibition || sinOffering
abbrev answerer : Person := «rav-aha-b-yaakov»
abbrev objector : Person := «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 5 = ["בשחיטת", "פרו", "של", "כהן", "גדול"]) ∧
    (answerer = «rav-aha-b-yaakov» ∧ slaughterValid true true = false ∧ slaughterValid true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 5 = ["אלא", "איסורי", "בעלמא", "קא", "חשיב"]) ∧
    (objector = «rav-ashi» ∧ counted true false = true ∧ counted false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonPriestSlaughteringTheHighPriestsBull
