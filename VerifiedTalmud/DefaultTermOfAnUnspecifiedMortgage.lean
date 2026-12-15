import VerifiedTalmud.Catalog
/-! 68a:3. Rav Ashi reports the elders of Mata Mehasya. Measure the lender’s enjoyment and one year in the same discrete units. Assume repayment is available. Hold the unspecified agreement and all other requirements fixed. -/
namespace Talmud.DefaultTermOfAnUnspecifiedMortgage
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אמרו", "לי", "סבי", "דמתא", "מחסיא", "סתם", "משכנתא", "שתא", "למאי", "נפקא", "מינה", "דאי", "אכיל", "לה", "שתא", "מצי", "מסלק", "ליה", "ואי", "לא", "לא", "מצי", "מסלק", "ליה"]

abbrev mayRemove (elapsed yearLength : Nat) : Prop := yearLength ≤ elapsed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (d y : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 11 = ["אמר", "רב", "אשי", "אמרו", "לי", "סבי", "דמתא", "מחסיא", "סתם", "משכנתא", "שתא"] ∧
     (words.drop 14).take 7 = ["דאי", "אכיל", "לה", "שתא", "מצי", "מסלק", "ליה"]) ∧
    ((¬ mayRemove d y ∧ mayRemove (d+1) y) ↔ d+1 = y) := by
  refine ⟨by decide, ?_⟩
  unfold mayRemove; omega

theorem consequence (d y n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 14).take 13 = ["דאי", "אכיל", "לה", "שתא", "מצי", "מסלק", "ליה", "ואי", "לא", "לא", "מצי", "מסלק", "ליה"]) ∧
    (mayRemove d y → mayRemove (d+n) y) := by
  refine ⟨by decide, ?_⟩
  unfold mayRemove; omega

end Talmud.DefaultTermOfAnUnspecifiedMortgage
