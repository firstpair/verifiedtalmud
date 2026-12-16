import VerifiedTalmud.Catalog
/-! 76a:1–4. The first compares the mothers. The second asks for uniform treatment of daughter and maternal grandmother. If uniformity were granted, only the ranking objection would remain. The missing uniformity still blocks this derivation. The following daughter-in-law comparison is posed as a further question. -/
namespace Talmud.TestingTheParallelBetweenFamilies
open Catalog

def paragraph1 : List String := ["מה", "להיא", "שכן", "אמה", "בשרפה", "תאמר", "בהוא", "שאמו", "בסקילה"]
def paragraph2 : List String := ["ועוד", "הוא", "כהיא", "מה", "היא", "לא", "חלקתה", "בה", "בין", "בתה", "לאם", "אמה", "אף", "הוא", "לא", "תחלוק", "בו", "בין", "בתו", "לאם", "אמו"]
def paragraph3 : List String := ["ולמאן", "דאמר", "סקילה", "חמורה", "מהאי", "קושיא", "לא", "נידונה"]
def paragraph4 : List String := ["אי", "מה", "הוא", "כלתו", "אסורה", "אף", "היא", "כלתה", "אסורה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev objections225 (burningHigher uniform : Bool) := burningHigher || !uniform

theorem textualCase (b : Bool) :
    ((words.drop 0).take 9 = ["מה", "להיא", "שכן", "אמה", "בשרפה", "תאמר", "בהוא", "שאמו", "בסקילה"] ∧
     (words.drop 14).take 7 = ["לא", "חלקתה", "בה", "בין", "בתה", "לאם", "אמה"]) ∧
    (objections225 b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 30).take 8 = ["ולמאן", "דאמר", "סקילה", "חמורה", "מהאי", "קושיא", "לא", "נידונה"] ∧
     (words.drop 38).take 9 = ["אי", "מה", "הוא", "כלתו", "אסורה", "אף", "היא", "כלתה", "אסורה"]) ∧
    (objections225 b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TestingTheParallelBetweenFamilies
