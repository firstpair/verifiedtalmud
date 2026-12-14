import VerifiedTalmud.Catalog
/-! 26a:1–3. The first flag marks a man who would have named each guest separately and excluded his father, the second Beit Hillel’s view. Naming each one makes all permitted on every view. They follow Rabbi Yose: a person is bound by the end of his words. Beit Shammai follow Rabbi Meir, who holds him to his first expression. -/
namespace Talmud.ExceptForFatherVowDispute
open Catalog

def paragraph1 : List String := ["ורבא", "אמר", "דכולי", "עלמא", "כל", "היכא", "דאמר", "אילו", "הייתי", "יודע", "שאבא", "ביניכם", "הייתי", "אומר", "פלוני", "ופלוני", "אסורין", "ואבא", "מותר", "כולם", "מותרין", "לא", "נחלקו", "אלא", "באומר", "אילו", "הייתי", "יודע", "שאבא", "ביניכם", "הייתי", "אומר", "כולכם", "אסורין", "חוץ", "מאבא"]
def paragraph2 : List String := ["בית", "שמאי", "סברי", "לה", "כרבי", "מאיר", "דאמר", "תפוס", "לשון", "ראשון"]
def paragraph3 : List String := ["ובית", "הלל", "סברי", "לה", "כרבי", "יוסי", "דאמר", "בגמר", "דבריו", "אדם", "נתפס"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev allPermitted (namedEachOne hillelView : Bool) : Bool := namedEachOne || hillelView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ורבא", "אמר"]) else
  if p = «rabbi-meir» then decide ((words.drop 39).take 3 = ["לה", "כרבי", "מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 49).take 3 = ["לה", "כרבי", "יוסי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 7 = ["פלוני", "ופלוני", "אסורין", "ואבא", "מותר", "כולם", "מותרין"]) ∧
    (allPermitted true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 53).take 4 = ["בגמר", "דבריו", "אדם", "נתפס"]) ∧
    (allPermitted false true = true ∧ allPermitted false false = false ∧ allPermitted n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ExceptForFatherVowDispute
