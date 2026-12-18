import VerifiedTalmud.Catalog
/-! 12a:4–7. Assume positive living costs and sufficient earnings. Keeping all earnings covers the costs whereas surrendering all of them does not. The reply supposes a shortfall for the wife and assumes sufficient labor value in the slave case. The resulting contrast needs no permission to confiscate earnings. -/
namespace Talmud.EarningsAndTheInferenceFromMaintenance
open Catalog

def paragraph4 : List String := ["שאם", "ירצה", "שלא", "לזון", "כו':", "שמעת", "מינה", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך"]
def paragraph5 : List String := ["הכא", "במאי", "עסקינן", "דא\"ל", "צא", "מעשה", "ידיך", "למזונותיך"]
def paragraph6 : List String := ["דכוותה", "גבי", "אשה", "דאמר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך", "אשה", "אמאי", "לא", "אשה", "בדלא", "ספקה"]
def paragraph7 : List String := ["עבד", "נמי", "בדלא", "ספיק", "עבדא", "דנהום", "כרסיה", "לא", "שויא", "למריה", "ולמרתיה", "למאי", "מיתבעי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev supported1297 (earnings cost : Nat) := cost ≤ earnings
abbrev kept1297 (earnings taken : Nat) := earnings - taken

theorem textualCase (e c : Nat) :
    ((words.drop 11).take 4 = ["עשה", "עמי", "ואיני", "זנך"] ∧
     (words.drop 19).take 4 = ["צא", "מעשה", "ידיך", "למזונותיך"]) ∧
    (0 < c → c ≤ e → supported1297 (kept1297 e 0) c ∧ ¬ supported1297 (kept1297 e e) c) := by
  refine ⟨by decide, ?_⟩
  unfold supported1297 kept1297
  omega

theorem consequence (w c s : Nat) :
    ((words.drop 35).take 3 = ["אשה", "בדלא", "ספקה"] ∧
     (words.drop 42).take 9 = ["עבדא", "דנהום", "כרסיה", "לא", "שויא", "למריה", "ולמרתיה", "למאי", "מיתבעי"]) ∧
    (w < c → c ≤ s → ¬ supported1297 w c ∧ supported1297 s c ∧ w < s) := by
  refine ⟨by decide, ?_⟩
  unfold supported1297
  omega

end Talmud.EarningsAndTheInferenceFromMaintenance
