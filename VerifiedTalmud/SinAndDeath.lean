import VerifiedTalmud.Catalog
/-! 73b:2–3. The flags say whether the union carries court execution and whether it carries karet; a mere prohibition carries neither. Karet is included as well. -/
namespace Talmud.SinAndDeath
open Catalog

def paragraph2 : List String := ["ואי", "כתב", "רחמנא", "חטא", "הוה", "אמינא", "אפילו", "חייבי", "לאוין", "כתב", "רחמנא", "מות"]
def paragraph3 : List String := ["ואי", "כתב", "רחמנא", "מות", "הוה", "אמינא", "חייבי", "מיתות", "בית", "דין", "אין", "חייבי", "כריתות", "לא", "כתב", "רחמנא", "חטא"]

def words : List String := paragraph2 ++ paragraph3
abbrev byDeath2286 (courtDeath karet : Bool) := courtDeath || karet
abbrev bySin2286 (courtDeath karet : Bool) := courtDeath || karet

theorem textualCase  :
    ((words.drop 0).take 12 = ["ואי", "כתב", "רחמנא", "חטא", "הוה", "אמינא", "אפילו", "חייבי", "לאוין", "כתב", "רחמנא", "מות"]) ∧
    (byDeath2286 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 17 = ["ואי", "כתב", "רחמנא", "מות", "הוה", "אמינא", "חייבי", "מיתות", "בית", "דין", "אין", "חייבי", "כריתות", "לא", "כתב", "רחמנא", "חטא"]) ∧
    (bySin2286 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinAndDeath
