import VerifiedTalmud.Catalog
/-! 124b:1–2. Complete Beit Shammai’s statement from 124a. The child, lulav and Torah scroll precede Beit Hillel’s opposing permission. The response treats the movement decree as following the carrying ban. It blocks the combination of a carrying ban with permission to move. -/
namespace Talmud.DoesCarryingImplyAMovementDecree
open Catalog

def paragraph1 : List String := ["אין", "מוציאין", "את", "הקטן", "ואת", "הלולב", "ואת", "ספר", "תורה", "לרה\"ר", "ובית", "הלל", "מתירין"]
def paragraph2 : List String := ["אימר", "דשמעת", "להו", "לבית", "שמאי", "הוצאה", "טלטול", "מי", "שמעת", "להו", "וטלטול", "גופיה", "לאו", "משום", "הוצאה", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev bridge259 (carryBan moveBan : Bool) := carryBan = true → moveBan = true

theorem textualCase  :
    ((words.drop 0).take 10 = ["אין", "מוציאין", "את", "הקטן", "ואת", "הלולב", "ואת", "ספר", "תורה", "לרה\"ר"] ∧
     (words.drop 10).take 3 = ["ובית", "הלל", "מתירין"]) ∧
    ((paragraph1.drop 2).take 7 = ["את","הקטן","ואת","הלולב","ואת","ספר","תורה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c m : Bool) :
    ((words.drop 18).take 5 = ["הוצאה", "טלטול", "מי", "שמעת", "להו"] ∧
     (words.drop 23).take 6 = ["וטלטול", "גופיה", "לאו", "משום", "הוצאה", "היא"]) ∧
    (¬ bridge259 c m ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.DoesCarryingImplyAMovementDecree
