import VerifiedTalmud.Catalog
/-! 106b:12. Under the supplied clause that none was resolved, the count of open questions is four hundred however the problems were divided between Doeg and Ahithophel. This is the local count in Sanhedrin. Holding fixed the four hundred questions that prompt Rava’s remark, any increase in the number solved between two tallies equals the reduction in the open count. The collective total alone gives no solution count. -/
namespace Talmud.FourHundredQuestionsUnresolved
open Catalog

def words : List String := ["א\"ר", "ארבע", "מאה", "בעיי'", "בעו", "דואג", "ואחיתופל", "במגדל", "הפורח", "באויר", "[ולא", "איפשט", "להו", "חד]", "אמר", "רבא", "רבותא", "למבעי", "בעיי", "בשני", "דרב", "יהודה", "כולי", "תנויי", "בנזיקין", "ואנן", "קא", "מתנינן", "טובא", "בעוקצין"]

def partitionQuestions (singleD singleA joint solved unsolved : Nat) := singleD + singleA + joint = 400 ∧ solved + unsolved = 400

def inPassage (p : Person) : Bool :=
  if p = «doeg» then decide ((words.drop 5).take 1 = ["דואג"]) else
  if p = «achitofel» then decide ((words.drop 6).take 1 = ["ואחיתופל"]) else
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  false

theorem textualCase (d a j s u : Nat) :
    (inPassage «doeg» = true ∧
     inPassage «achitofel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 6 = ["ארבע", "מאה", "בעיי'", "בעו", "דואג", "ואחיתופל"] ∧
     (words.drop 10).take 4 = ["[ולא", "איפשט", "להו", "חד]"]) ∧
    (partitionQuestions d a j s u → s = 0 → u = d+a+j ∧ u = 400) := by
  refine ⟨by decide, ?_⟩
  unfold partitionQuestions
  omega

theorem consequence (d a j s u t v : Nat) :
    (inPassage «doeg» = true ∧
     inPassage «achitofel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 5 = ["אמר", "רבא", "רבותא", "למבעי", "בעיי"] ∧
     (words.drop 1).take 6 = ["ארבע", "מאה", "בעיי'", "בעו", "דואג", "ואחיתופל"]) ∧
    (partitionQuestions d a j s u → partitionQuestions d a j t v → s ≤ t → t-s = u-v) := by
  refine ⟨by decide, ?_⟩
  unfold partitionQuestions
  omega

end Talmud.FourHundredQuestionsUnresolved
