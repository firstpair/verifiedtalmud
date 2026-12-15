import VerifiedTalmud.Catalog
/-! 80b:14. True represents the husband’s heirs and the marriage contract. False represents the father’s heirs and the property she brought. The question presents alternatives. Rav Amram introduces a proof, whose continuation is beyond the cited paragraph. -/
namespace Talmud.TheHeirsAndTheBurialQuestion
open Catalog

def words : List String := ["גמ׳", "איבעיא", "להו", "שומרת", "יבם", "שמתה", "מי", "קוברה", "יורשי", "הבעל", "קברי", "לה", "דקא", "ירתי", "כתובה", "או", "דלמא", "יורשי", "האב", "קברי", "לה", "דקא", "ירתי", "נכסים", "הנכנסין", "והיוצאין", "עמה", "אמר", "רב", "עמרם", "תא", "שמע", "דתניא", "שומרת", "יבם", "שמתה"]

abbrev candidate (husbandSide contractBasis : Bool) := husbandSide == contractBasis

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 28).take 2 = ["רב", "עמרם"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-amram» = true ∧
     (words.drop 8).take 7 = ["יורשי", "הבעל", "קברי", "לה", "דקא", "ירתי", "כתובה"] ∧
     (words.drop 17).take 10 = ["יורשי", "האב", "קברי", "לה", "דקא", "ירתי", "נכסים", "הנכנסין", "והיוצאין", "עמה"]) ∧
    (candidate true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-amram» = true ∧
     (words.drop 27).take 9 = ["אמר", "רב", "עמרם", "תא", "שמע", "דתניא", "שומרת", "יבם", "שמתה"]) ∧
    (candidate true b ≠ candidate false b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheHeirsAndTheBurialQuestion
