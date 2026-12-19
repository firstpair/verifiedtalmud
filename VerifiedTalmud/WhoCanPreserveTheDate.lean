import VerifiedTalmud.Catalog
/-! 31b:9–11. Use erasure, protection of a niece, and testimony from writing as separate possible failures. When witnesses remember independently the date adds no admissible case. Keep kinship and memory fixed. The answer changes the incentive of the woman holding her divorce document, leaving the other two modeled risks unchanged. -/
namespace Talmud.WhoCanPreserveTheDate
open Catalog

def paragraph9 : List String := ["אב\"א", "משום", "דלא", "אפשר", "היכי", "ליעביד", "לינחה", "גבי", "דידה", "מחקה", "ליה", "לינחה", "גבי", "דידיה", "זמנין", "דבת", "אחותו", "היא", "ומחפה", "עלה"]
def paragraph10 : List String := ["לינחה", "גבי", "עדים", "אי", "דזכירי", "ליתו", "ליסהוד", "ואי", "לא", "זמנין", "דחזו", "מכתבא", "ואתו", "מסהדי", "ורחמנא", "אמר", "מפיהם", "ולא", "מפי", "כתבם"]
def paragraph11 : List String := ["אי", "הכי", "בגירושין", "נמי", "נימא", "הכי", "התם", "להצלה", "דידה", "קאתי", "הכא", "לחובה", "דידה", "קאתי:"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Keeper where
  | woman | man | witnesses
  deriving DecidableEq
def risk (k : Keeper) (divorce relative remembers : Bool) := match k with
  | .woman => !divorce
  | .man => relative
  | .witnesses => !remembers
def testimony (memory record allowWritten : Bool) := memory || (record && allowWritten)

theorem textualCase (k : Keeper) (memory record : Bool) :
    ((words.drop 6).take 5 = ["לינחה", "גבי", "דידה", "מחקה", "ליה"] ∧
     (words.drop 12).take 8 = ["גבי", "דידיה", "זמנין", "דבת", "אחותו", "היא", "ומחפה", "עלה"] ∧
     (words.drop 23).take 4 = ["אי", "דזכירי", "ליתו", "ליסהוד"] ∧
     (words.drop 36).take 4 = ["מפיהם", "ולא", "מפי", "כתבם"]) ∧
    (risk k false true false = true ∧ testimony memory record false = memory ∧ (testimony memory record true ≠ testimony memory record false ↔ memory = false ∧ record = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases memory <;> cases record <;> decide

theorem consequence (k : Keeper) (kin mem : Bool) :
    ((words.drop 40).take 14 = ["אי", "הכי", "בגירושין", "נמי", "נימא", "הכי", "התם", "להצלה", "דידה", "קאתי", "הכא", "לחובה", "דידה", "קאתי:"]) ∧
    (risk k true kin mem ≠ risk k false kin mem ↔ k = .woman) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases kin <;> cases mem <;> decide

end Talmud.WhoCanPreserveTheDate
