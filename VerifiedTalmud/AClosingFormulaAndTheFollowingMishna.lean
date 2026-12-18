import VerifiedTalmud.Catalog
/-! 52a:4–5. A preceding discussion supplies a referent for the closing formula. That alone leaves the timing of the summary unexplained. The parallel opening of the next topic supplies the occasion to close the earlier topic. Hold the preceding discussion fixed. -/
namespace Talmud.AClosingFormulaAndTheFollowingMishna
open Catalog

def paragraph4 : List String := ["זו", "מצות", "הנסקלין:", "מאי", "תנא", "דקתני", "זו", "מצות", "הנסקלין"]
def paragraph5 : List String := ["משום", "דתנא", "נגמר", "הדין", "מוציאין", "אותו", "לסקלו", "בית", "הסקילה", "היה", "גבוה", "שתי", "קומות", "ואיידי", "דקא", "בעי", "למיתנא", "מצות", "הנשרפין", "תנא", "נמי", "זו", "מצות", "הנסקלין:"]

def words : List String := paragraph4 ++ paragraph5
abbrev framing1308 (earlier next : Bool) := earlier = true ∧ next = true

theorem textualCase  :
    ((words.drop 0).take 3 = ["זו", "מצות", "הנסקלין:"] ∧
     (words.drop 3).take 6 = ["מאי", "תנא", "דקתני", "זו", "מצות", "הנסקלין"]) ∧
    (¬ framing1308 true false ∧ ¬ framing1308 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 9).take 4 = ["משום", "דתנא", "נגמר", "הדין"] ∧
     (words.drop 22).take 6 = ["ואיידי", "דקא", "בעי", "למיתנא", "מצות", "הנשרפין"]) ∧
    (framing1308 true n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.AClosingFormulaAndTheFollowingMishna
