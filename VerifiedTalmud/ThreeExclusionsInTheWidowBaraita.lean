import VerifiedTalmud.Catalog
/-! 14a:10. Each flag marks one of the three lineage concerns in order. This test asks only whether all three are absent. The text introduces him after the list. The three exclusions precede his speech, which has not yet been quoted. -/
namespace Talmud.ThreeExclusionsInTheWidowBaraita
open Catalog

def words : List String := ["תנו", "רבנן", "איזוהי", "אלמנת", "עיסה", "כל", "שאין", "בה", "לא", "משום", "ממזרות", "ולא", "משום", "נתינות", "ולא", "משום", "עבדי", "מלכים", "אמר", "רבי", "מאיר"]

abbrev passes (mamzer gibeonite royalSlave : Bool) := !(mamzer || gibeonite || royalSlave)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 19).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 10 = ["לא", "משום", "ממזרות", "ולא", "משום", "נתינות", "ולא", "משום", "עבדי", "מלכים"]) ∧
    (passes a b c = true ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 3 = ["אמר", "רבי", "מאיר"]) ∧
    ((words.reverse.take 3).reverse = ["אמר","רבי","מאיר"] ∧ passes false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeExclusionsInTheWidowBaraita
