import VerifiedTalmud.Catalog
/-! 57a:22. Use true for Israel on each side of the pair. Whatever the value supplied for the unlisted fourth pair, the two prohibitions and one permission are preserved. Allow the unlisted entry to vary without importing any other rule. The two completions disagree exactly when both parties are Israel. -/
namespace Talmud.AhaAndTheThreeWageCases
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "לא", "נצרכה", "אלא", "לכובש", "שכר", "שכיר", "כותי", "בכותי", "וכותי", "בישראל", "אסור", "ישראל", "בכותי", "מותר"]

def forbidden (fallback payerIsrael workerIsrael : Bool) := if payerIsrael then workerIsrael && fallback else true

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 2).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 10).take 3 = ["לכובש", "שכר", "שכיר"] ∧
     (words.drop 13).take 5 = ["כותי", "בכותי", "וכותי", "בישראל", "אסור"] ∧
     (words.drop 18).take 3 = ["ישראל", "בכותי", "מותר"]) ∧
    (forbidden b false false = true ∧ forbidden b false true = true ∧ forbidden b true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p w : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 13).take 2 = ["כותי", "בכותי"] ∧
     (words.drop 15).take 2 = ["וכותי", "בישראל"] ∧
     (words.drop 18).take 2 = ["ישראל", "בכותי"]) ∧
    (forbidden true p w ≠ forbidden false p w ↔ p = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

end Talmud.AhaAndTheThreeWageCases
