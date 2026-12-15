import VerifiedTalmud.Catalog
/-! 147a:1–3. Assume the donor made the absence of a son or pregnancy his express reason. Then the outcome does not turn on acceptance of unstated motives. Hold the mistaken premise fixed and compare an operative statement with a remark that supplies no express condition. The latter is the rejected possibility. -/
namespace Talmud.TheDonorsExpressReason
open Catalog

def paragraph1 : List String := ["דומה", "שיש", "לי", "בן", "עכשיו", "שאין", "לי", "בן", "נכסי", "לפלוני", "היה", "חולה", "ומוטל", "במטה", "ואמרו", "לו", "נכסיו", "למי", "אמר", "להן", "דומה", "שאשתי", "מעוברת", "עכשיו", "שאין", "אשתי", "מעוברת", "נכסי", "לפלוני", "ונודע", "שיש", "לו", "בן", "או", "שהיתה", "אשתו", "מעוברת", "אין", "מתנתו", "מתנה"]
def paragraph2 : List String := ["לימא", "ר'", "שמעון", "בן", "מנסיא", "היא", "ולא", "רבנן", "אפי'", "תימא", "רבנן", "דומה", "שאני"]
def paragraph3 : List String := ["ודקארי", "לה", "מאי", "קארי", "לה", "מהו", "דתימא", "צעריה", "הוא", "דקא", "מדכר", "קא", "משמע", "לן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev defeated (stated inferred mistake : Bool) := mistake && (stated || inferred)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 41).take 4 = ["ר'", "שמעון", "בן", "מנסיא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 29).take 11 = ["ונודע", "שיש", "לו", "בן", "או", "שהיתה", "אשתו", "מעוברת", "אין", "מתנתו", "מתנה"] ∧
     (words.drop 48).take 5 = ["אפי'", "תימא", "רבנן", "דומה", "שאני"]) ∧
    (defeated true i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 60).take 7 = ["צעריה", "הוא", "דקא", "מדכר", "קא", "משמע", "לן"]) ∧
    (defeated true i true ≠ defeated false i true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheDonorsExpressReason
