import VerifiedTalmud.Catalog
/-! 47a:12. The conclusion follows Nahman bar Yitzhak. The answer confines the baraita cited for Ravina to paternal acknowledgment, distinguishing a claim about the father’s own status. The baraita concerns the specific authority of acknowledgment. The father’s claim to be a gentile supplies no such extension in this answer. -/
namespace Talmud.AcknowledgmentAndTheLimitsOfTestimony
open Catalog

def words : List String := ["והלכתא", "כוותיה", "דרב", "נחמן", "בר", "יצחק", "והתניא", "כוותיה", "דרבינא", "ההוא", "לענין", "יכיר", "איתמר"]

abbrev supports125 (acknowledgment selfClaim : Bool) := acknowledgment && !selfClaim

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 4 = ["דרב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 6 = ["והלכתא", "כוותיה", "דרב", "נחמן", "בר", "יצחק"] ∧
     (words.drop 6).take 3 = ["והתניא", "כוותיה", "דרבינא"]) ∧
    (supports125 true false = true ∧ supports125 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 9).take 4 = ["ההוא", "לענין", "יכיר", "איתמר"]) ∧
    (supports125 a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AcknowledgmentAndTheLimitsOfTestimony
