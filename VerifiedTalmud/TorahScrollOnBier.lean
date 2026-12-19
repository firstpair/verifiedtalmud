import VerifiedTalmud.Catalog
/-! 17a:4–5. On bier. We do not say. -/
namespace Talmud.TorahScrollOnBier
open Catalog

def paragraph4 : List String := ["אלא", "שהניחו", "ס\"ת", "על", "מטתו", "ואמרו", "קיים", "זה", "מה", "שכתוב", "בזה"]
def paragraph5 : List String := ["והאידנא", "נמי", "עבדינן", "הכי", "אפוקי", "מפקינן", "אנוחי", "לא", "מנחינן", "ואיבעית", "אימא", "אנוחי", "נמי", "מנחינן", "קיים", "לא", "אמרינן"]

def words : List String := paragraph4 ++ paragraph5
abbrev placed4808 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["שהניחו", "ס\"ת", "על", "מטתו"]) ∧
    (placed4808 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["קיים", "לא", "אמרינן"]) ∧
    (placed4808 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahScrollOnBier
