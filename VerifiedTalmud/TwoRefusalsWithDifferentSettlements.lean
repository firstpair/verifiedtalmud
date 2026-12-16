import VerifiedTalmud.Catalog
/-! 24a:2–3. The coordinates record drinking and collecting the settlement. The two refusals agree on the first and differ on the second. Exhaust the three cases of the first clause and the two of the second. The last case concerns the husband’s conduct on the journey. -/
namespace Talmud.TwoRefusalsWithDifferentSettlements
open Catalog

def paragraph2 : List String := ["ואלו", "לא", "שותות", "ולא", "נוטלות", "כתובה", "האומרת", "טמאה", "אני", "ושבאו", "לה", "עדים", "שהיא", "טמאה", "והאומרת", "איני", "שותה"]
def paragraph3 : List String := ["אמר", "בעלה", "איני", "משקה", "ושבעלה", "בא", "עליה", "בדרך", "נוטלות", "כתובה", "ולא", "שותות"]

def words : List String := paragraph2 ++ paragraph3
inductive Cause113 where | admission | witnesses | herRefusal | hisRefusal | onWay deriving DecidableEq
open Cause113
def result113 : Cause113 → Bool × Bool
  | hisRefusal | onWay => (false,true)
  | _ => (false,false)

theorem textualCase  :
    ((words.drop 14).take 3 = ["והאומרת", "איני", "שותה"] ∧
     (words.drop 17).take 4 = ["אמר", "בעלה", "איני", "משקה"] ∧
     (words.drop 25).take 4 = ["נוטלות", "כתובה", "ולא", "שותות"]) ∧
    ((result113 herRefusal).1 = (result113 hisRefusal).1 ∧ (result113 herRefusal).2 ≠ (result113 hisRefusal).2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Cause113) :
    ((words.drop 0).take 6 = ["ואלו", "לא", "שותות", "ולא", "נוטלות", "כתובה"] ∧
     (words.drop 6).take 3 = ["האומרת", "טמאה", "אני"] ∧
     (words.drop 9).take 3 = ["ושבאו", "לה", "עדים"] ∧
     (words.drop 21).take 4 = ["ושבעלה", "בא", "עליה", "בדרך"]) ∧
    (result113 c = (false,true) ↔ c = hisRefusal ∨ c = onWay) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoRefusalsWithDifferentSettlements
