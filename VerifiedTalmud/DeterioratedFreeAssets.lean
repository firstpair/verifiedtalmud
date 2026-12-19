import VerifiedTalmud.Catalog
/-! 95a:12. Take the remaining land to cover the debt even at low quality. Both proposed time tests protect purchasers while free assets remain available. Model blight as loss of the previously sufficient assets. The two tests disagree on this transition. The question here supplies no final ruling. -/
namespace Talmud.DeterioratedFreeAssets
open Catalog

def words : List String := ["תנן", "התם", "אין", "נפרעין", "מנכסים", "משועבדים", "במקום", "שיש", "נכסים", "בני", "חורין", "ואפי'", "הן", "זיבורית", "איבעיא", "להו", "אישתדוף", "בני", "חרי", "מהו", "דליטרוף", "ממשעבדי"]

def barCollection (countAtSale thenFree nowFree : Bool) :=
  if countAtSale then thenFree else nowFree

theorem textualCase (atSale : Bool) :
    ((words.drop 2).take 12 = ["אין", "נפרעין", "מנכסים", "משועבדים", "במקום", "שיש", "נכסים", "בני", "חורין", "ואפי'", "הן", "זיבורית"]) ∧
    (barCollection atSale true true = true) := by
  refine ⟨by decide, ?_⟩
  cases atSale <;> decide

theorem consequence (test : Bool) :
    ((words.drop 16).take 6 = ["אישתדוף", "בני", "חרי", "מהו", "דליטרוף", "ממשעבדי"]) ∧
    (barCollection test true false = test ∧ barCollection true true false ≠ barCollection false true false) := by
  refine ⟨by decide, ?_⟩
  cases test <;> decide

end Talmud.DeterioratedFreeAssets
