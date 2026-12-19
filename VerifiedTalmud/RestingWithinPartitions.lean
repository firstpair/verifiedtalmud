import VerifiedTalmud.Catalog
/-! 44b:15–16. The flag says whether he rested there. No. -/
namespace Talmud.RestingWithinPartitions
open Catalog

def paragraph15 : List String := ["אמר", "ליה", "ולא", "שני", "לך", "בין", "היכא", "דשבת", "באויר", "מחיצות", "מבעוד", "יום", "להיכא", "דלא", "שבת", "באויר", "מחיצות", "מבעוד", "יום"]
def paragraph16 : List String := ["והיכא", "דלא", "שבת", "לא"]

def words : List String := paragraph15 ++ paragraph16
abbrev permitted4110 (rested : Bool) : Bool := rested

theorem textualCase  :
    ((words.drop 5).take 7 = ["בין", "היכא", "דשבת", "באויר", "מחיצות", "מבעוד", "יום"]) ∧
    (permitted4110 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 4 = ["והיכא", "דלא", "שבת", "לא"]) ∧
    (permitted4110 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RestingWithinPartitions
