import VerifiedTalmud.Catalog
/-! 125b:11–12. The first flag takes the view of Rabban Shimon ben Gamliel; the second says the branches were designated for sitting. The first tanna requires tying; Rabban Shimon ben Gamliel does not. The first flag says the branch is still attached to its vine, as Rav Sheshet explains; the second is Rav Ashi’s decree lest one cut a detached branch. Either reason requires the tie. -/
namespace Talmud.VineBranchTiedToThePitcher
open Catalog

def paragraph11 : List String := ["דתניא", "חריות", "של", "דקל", "שגדרן", "לעצים", "ונמלך", "עליהן", "לישיבה", "צריך", "לקשור", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אין", "צריך", "לקשור"]
def paragraph12 : List String := ["אמר", "רב", "ששת", "אפי'", "תימא", "רשב\"ג", "הכא", "במאי", "עסקינן", "במחוברת", "באביה", "אי", "הכי", "קא", "משתמש", "במחובר", "לקרקע", "למטה", "מג'", "רב", "אשי", "אמר", "אפי'", "תימא", "בתלושה", "גזירה", "שמא", "יקטום:"]

def words : List String := paragraph11 ++ paragraph12
abbrev tieRequired (rsbgView designatedForSitting : Bool) := !rsbgView && designatedForSitting
abbrev branchNeedsTie (attachedToVine decreeLestCut : Bool) := attachedToVine || decreeLestCut

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  if p = «rav-sheshet» then decide ((words.drop 19).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rav-ashi» then decide ((words.drop 38).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 8 = ["רבן", "שמעון", "בן", "גמליאל", "אומר", "אין", "צריך", "לקשור"]) ∧
    (tieRequired true s = false ∧ tieRequired false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 44).take 3 = ["גזירה", "שמא", "יקטום:"]) ∧
    (branchNeedsTie true d = true ∧ branchNeedsTie a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.VineBranchTiedToThePitcher
