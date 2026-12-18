import VerifiedTalmud.Catalog
/-! 41b:6–7. The flag says whether the statue is whole. Whole statues are forbidden, following Rabbi Meir. -/
namespace Talmud.StatueFragments
open Catalog

def paragraph6 : List String := ["איתיביה", "המוצא", "שברי", "צלמים", "הרי", "אלו", "מותרין", "הא", "שברי", "עבודת", "כוכבים", "אסורין"]
def paragraph7 : List String := ["לא", "תימא", "שברי", "עבודת", "כוכבים", "אסורין", "אלא", "אימא", "הא", "צלמים", "עצמן", "אסורין", "וסתמא", "כר'", "מאיר"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbidden2298 (whole : Bool) := whole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 25).take 2 = ["כר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["המוצא", "שברי", "צלמים", "הרי", "אלו", "מותרין"]) ∧
    (forbidden2298 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 6 = ["אלא", "אימא", "הא", "צלמים", "עצמן", "אסורין"]) ∧
    (forbidden2298 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StatueFragments
