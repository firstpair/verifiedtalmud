import VerifiedTalmud.Catalog
/-! 51a:2–3. The flags mark the boy’s allowance and its purpose for the girl: raise the boy’s, for the girl’s sake. The flags mark a maidservant he would be given and the two benefits here. If he would be given a maidservant, all the more where both orphans benefit. -/
namespace Talmud.RavaRaisesTheOrphanBoy
open Catalog

def paragraph2 : List String := ["ההוא", "יתום", "ויתומה", "דאתו", "לקמיה", "דרבא", "אמר", "להו", "רבא", "העלו", "ליתום", "בשביל", "יתומה", "אמרי", "ליה", "רבנן", "לרבא", "והא", "מר", "הוא", "דאמר", "ממקרקעי", "ולא", "ממטלטלי", "בין", "למזוני", "בין", "לכתובה", "ובין", "לפרנסה"]
def paragraph3 : List String := ["אמר", "להו", "אילו", "רצה", "שפחה", "לשמשו", "מי", "לא", "יהבינן", "ליה", "כל", "שכן", "הכא", "דאיכא", "תרתי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev raised (orphanBoy forGirl : Bool) := orphanBoy && forGirl
abbrev given (maidservant twoBenefits : Bool) := maidservant || twoBenefits

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["דרבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["העלו", "ליתום", "בשביל", "יתומה"]) ∧
    (raised true true = true ∧ raised b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 8 = ["אילו", "רצה", "שפחה", "לשמשו", "מי", "לא", "יהבינן", "ליה"]) ∧
    (given true t = true ∧ given m true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.RavaRaisesTheOrphanBoy
