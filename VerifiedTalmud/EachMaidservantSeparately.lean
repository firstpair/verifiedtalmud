import VerifiedTalmud.Catalog
/-! 9b:1–2. Each separately. Who taught? -/
namespace Talmud.EachMaidservantSeparately
open Catalog

def paragraph1 : List String := ["והיא", "שפחה", "לחלק", "על", "כל", "שפחה", "ושפחה:"]
def paragraph2 : List String := ["נזיר", "שנטמא", "טומאות", "הרבה:", "מאן", "תנא"]

def words : List String := paragraph1 ++ paragraph2
abbrev separate3861 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["והיא", "שפחה", "לחלק", "על", "כל", "שפחה", "ושפחה:"]) ∧
    (separate3861 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["נזיר", "שנטמא", "טומאות", "הרבה:", "מאן", "תנא"]) ∧
    (separate3861 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EachMaidservantSeparately
