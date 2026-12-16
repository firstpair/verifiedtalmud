import VerifiedTalmud.Catalog
/-! 48b:1–2. The proposed reading of the baraita requires the father to swear before collection. In this objection the exception follows Rabban Shimon ben Gamliel where witnesses attest to the dying lender’s declaration of nonpayment. -/
namespace Talmud.CollectionAfterTheBorrowerDiesFirst
open Catalog

def paragraph1 : List String := ["שהבן", "גובה", "בין", "בשבועה", "ובין", "שלא", "בשבועה", "והאב", "אינו", "גובה", "אלא", "בשבועה", "היכי", "דמי", "דמת", "לוה", "בחיי", "מלוה"]
def paragraph2 : List String := ["וקתני", "שהבן", "גובה", "בין", "בשבועה", "ובין", "שלא", "בשבועה", "בשבועה", "שבועת", "יורשין", "שלא", "בשבועה", "כרשב\"ג"]

def words : List String := paragraph1 ++ paragraph2
abbrev collection174 (son oath witnesses : Bool) := oath || (son && witnesses)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 31).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase (o w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 5 = ["והאב", "אינו", "גובה", "אלא", "בשבועה"] ∧
     (words.drop 14).take 4 = ["דמת", "לוה", "בחיי", "מלוה"]) ∧
    (collection174 false o w = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 26).take 6 = ["בשבועה", "שבועת", "יורשין", "שלא", "בשבועה", "כרשב\"ג"]) ∧
    (collection174 true false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CollectionAfterTheBorrowerDiesFirst
