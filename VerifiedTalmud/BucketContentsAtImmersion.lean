import VerifiedTalmud.Catalog
/-! 78b:7–8. For a bucket full of spittle the contents interrupt contact. Immersion gives the same result as omission. Urine is treated as water here. With all other conditions met, effective immersion follows actual immersion. -/
namespace Talmud.BucketContentsAtImmersion
open Catalog

def paragraph7 : List String := ["ורמינהי", "דלי", "שהוא", "מלא", "רוקין", "והטבילו", "כאילו", "לא", "טבל"]
def paragraph8 : List String := ["מי", "רגלים", "רואין", "אותו", "כאילו", "הן", "מים"]

def words : List String := paragraph7 ++ paragraph8
abbrev cleans130 (immersed waterLike : Bool) := immersed && waterLike

theorem textualCase (i : Bool) :
    ((words.drop 1).take 8 = ["דלי", "שהוא", "מלא", "רוקין", "והטבילו", "כאילו", "לא", "טבל"]) ∧
    (cleans130 i false = cleans130 false false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 9).take 7 = ["מי", "רגלים", "רואין", "אותו", "כאילו", "הן", "מים"]) ∧
    (cleans130 i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BucketContentsAtImmersion
