import VerifiedTalmud.Catalog
/-! 67b:3. Record assent in the first coordinate and concern for a minority in the second. Exhibit two distinct positions with shared assent. In the two-issue model the remaining disagreement is precisely whether to account for the minority. -/
namespace Talmud.NahmansRuleAndTheMinorityDispute
open Catalog

def words : List String := ["לימא", "דרב", "נחמן", "תנאי", "היא", "לא", "דכ\"ע", "אית", "להו", "דרב", "נחמן", "והכא", "בחוששין", "למיעוטא", "קמיפלגי"]

abbrev position (accepts cautious : Bool) := (accepts,cautious)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 6 = ["לא", "דכ\"ע", "אית", "להו", "דרב", "נחמן"]) ∧
    ((position true true).1 = (position true false).1 ∧ position true true ≠ position true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 11).take 4 = ["והכא", "בחוששין", "למיעוטא", "קמיפלגי"]) ∧
    (position true a ≠ position true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NahmansRuleAndTheMinorityDispute
