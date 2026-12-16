import VerifiedTalmud.Catalog
/-! 66a:1. The buyer needs to stipulate the condition but the seller supplies the assurance. True designates the buyer in each role. With the buyer as beneficiary, his own stipulation removes this mismatch. That alone does not settle other contract requirements. -/
namespace Talmud.WhoStipulatedTheBuyersCondition
open Catalog

def words : List String := ["פטומי", "מילי", "בעלמא", "הוא", "אמר", "ליה", "רב", "אשי", "לאמימר", "טעמא", "מאי", "כיון", "דלוקח", "בעי", "לאתנויי", "והכא", "מוכר", "קא", "מתני", "אמרת", "פטומי", "מילי", "בעלמא", "הוא"]

abbrev mismatch118 (needsBuyer speaksBuyer : Bool) := needsBuyer != speaksBuyer

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["רב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 8).take 1 = ["לאמימר"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 4).take 5 = ["אמר", "ליה", "רב", "אשי", "לאמימר"] ∧
     (words.drop 11).take 8 = ["כיון", "דלוקח", "בעי", "לאתנויי", "והכא", "מוכר", "קא", "מתני"]) ∧
    (mismatch118 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 19).take 5 = ["אמרת", "פטומי", "מילי", "בעלמא", "הוא"]) ∧
    (mismatch118 true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhoStipulatedTheBuyersCondition
