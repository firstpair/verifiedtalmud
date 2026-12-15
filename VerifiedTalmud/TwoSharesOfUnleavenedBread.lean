import VerifiedTalmud.Catalog
/-! 78a:5–6. Use the order of the Mishnah and normalize the two spellings of the poached preparation. Assume equal portions for the two retained kinds and measure in whole Jerusalem kav. -/
namespace Talmud.TwoSharesOfUnleavenedBread
open Catalog

def paragraph5 : List String := ["מתני׳", "המילואים", "היו", "באין", "כמצה", "שבתודה", "חלות", "ורקיקין", "ורביכה"]
def paragraph6 : List String := ["נזירות", "היתה", "באה", "שתי", "ידות", "כמצה", "של", "תודה", "חלות", "ורקיקין", "ואין", "בה", "רבוכה", "נמצא", "עשרה", "קבין", "ירושלמית", "שהן", "ששה", "עשרונות", "ועודיין:"]

def words : List String := paragraph5 ++ paragraph6
abbrev inauguration := ["חלות", "רקיקין", "רביכה"]
abbrev nazirite := ["חלות", "רקיקין"]

theorem textualCase  :
    ((words.drop 6).take 3 = ["חלות", "ורקיקין", "ורביכה"] ∧
     (words.drop 17).take 5 = ["חלות", "ורקיקין", "ואין", "בה", "רבוכה"]) ∧
    (inauguration = nazirite ++ ["רביכה"] ∧ "רביכה" ∉ nazirite) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 12).take 2 = ["שתי", "ידות"] ∧
     (words.drop 22).take 4 = ["נמצא", "עשרה", "קבין", "ירושלמית"]) ∧
    (n + n = 10 ↔ n = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoSharesOfUnleavenedBread
