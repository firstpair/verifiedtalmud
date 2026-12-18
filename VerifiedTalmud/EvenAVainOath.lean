import VerifiedTalmud.Catalog
/-! 46b:8. The flag says whether his false oath was a vain oath. Even that makes him suspect. -/
namespace Talmud.EvenAVainOath
open Catalog

def words : List String := ["וכשנגדו", "חשוד", "[וכו']", "ואפי'", "שבועת", "שוא:", "מאי", "אפילו", "שבועת", "שוא"]

abbrev suspect2693 (vainOath : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["וכשנגדו", "חשוד"]) ∧
    (suspect2693 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 7 = ["ואפי'", "שבועת", "שוא:", "מאי", "אפילו", "שבועת", "שוא"]) ∧
    (suspect2693 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenAVainOath
