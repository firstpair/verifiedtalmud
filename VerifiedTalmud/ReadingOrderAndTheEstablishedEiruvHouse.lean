import VerifiedTalmud.Catalog
/-! 59a:21. Number the three positions in the stated order. The Levite alone follows the priest and precedes the Israelite. The heading and the conclusions of the two enactments repeat the same three-word rationale. Compare the two closing formulas directly. -/
namespace Talmud.ReadingOrderAndTheEstablishedEiruvHouse
open Catalog

def words : List String := ["מתני׳", "אלו", "דברים", "אמרו", "מפני", "דרכי", "שלום", "כהן", "קורא", "ראשון", "ואחריו", "לוי", "ואחריו", "ישראל", "מפני", "דרכי", "שלום", "מערבין", "בבית", "ישן", "מפני", "דרכי", "שלום"]

inductive Reader171 where | priest | levite | israelite deriving DecidableEq
open Reader171
abbrev rank171 : Reader171 → Nat | priest => 1 | levite => 2 | israelite => 3

theorem textualCase (r : Reader171) :
    ((words.drop 7).take 7 = ["כהן", "קורא", "ראשון", "ואחריו", "לוי", "ואחריו", "ישראל"]) ∧
    ((rank171 priest < rank171 r ∧ rank171 r < rank171 israelite) ↔ r = levite) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 1).take 6 = ["אלו", "דברים", "אמרו", "מפני", "דרכי", "שלום"] ∧
     (words.drop 13).take 10 = ["ישראל", "מפני", "דרכי", "שלום", "מערבין", "בבית", "ישן", "מפני", "דרכי", "שלום"]) ∧
    ((words.filter (· == "שלום")).length = 3 ∧ (words.drop 14).take 3 = words.drop 20) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReadingOrderAndTheEstablishedEiruvHouse
