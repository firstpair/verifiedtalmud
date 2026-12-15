import VerifiedTalmud.Catalog
/-! 75a:5–7. No fire remains. Compare the proposed single wording with the repeated requirement in the second answer. In the alternative explanation require the prohibited wood itself to remain as a heat source. -/
namespace Talmud.ResidualHeatAndTheRepeatedFireClause
open Catalog

def paragraph5 : List String := ["טעמא", "דגלי", "רחמנא", "צלי", "אש", "צלי", "אש", "שתי", "פעמים", "הא", "לא", "גלי", "רחמנא", "הוי", "אמינא", "צלי", "אש", "הוא"]
def paragraph6 : List String := ["א\"ל", "גלי", "רחמנא", "התם", "וילפינן", "מינה"]
def paragraph7 : List String := ["ואי", "בעית", "אימא", "התם", "טעמא", "דכתב", "רחמנא", "צלי", "אש", "שתי", "פעמים", "הא", "לא", "כתב", "רחמנא", "צלי", "אש", "שתי", "פעמים", "הוה", "אמינא", "אאש", "קפיד", "רחמנא", "ואפילו", "גרפו", "נמי", "צלי", "אש", "הוא", "אבל", "הכא", "אעצים", "דאיסורא", "קא", "קפיד", "רחמנא", "והא", "ליתנהו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev roastTest (repeated fire residual : Bool) := fire || (!repeated && residual)
abbrev woodGround (wood presentHeat : Bool) := wood && presentHeat

theorem textualCase (h : Bool) :
    ((words.drop 3).take 6 = ["צלי", "אש", "צלי", "אש", "שתי", "פעמים"] ∧
     (words.drop 48).take 6 = ["ואפילו", "גרפו", "נמי", "צלי", "אש", "הוא"]) ∧
    (roastTest false false h ≠ roastTest true false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 54).take 9 = ["אבל", "הכא", "אעצים", "דאיסורא", "קא", "קפיד", "רחמנא", "והא", "ליתנהו"]) ∧
    (woodGround false h = false ∧ woodGround true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ResidualHeatAndTheRepeatedFireClause
