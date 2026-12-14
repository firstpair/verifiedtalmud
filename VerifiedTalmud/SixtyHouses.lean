import VerifiedTalmud.Catalog
/-! 7b:1–2. The report sets the distance at sixty houses. Rav Mari’s namesakes are not distinguished here. Number houses outward from one. The preceding line limits the case to a call heard by day. -/
namespace Talmud.SixtyHouses
open Catalog

def paragraph1 : List String := ["דשמעה", "קליה", "ביממא"]
def paragraph2 : List String := ["עבד", "רב", "מרי", "עובדא", "עד", "שתין", "בתי"]

def words : List String := paragraph1 ++ paragraph2


theorem textualCase (n : Nat) :
    ((words.drop 7).take 3 = ["עד", "שתין", "בתי"]) ∧
    (n = 60 → n = 6 * 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n h : Nat) :
    ((words.drop 0).take 3 = ["דשמעה", "קליה", "ביממא"]) ∧
    (n = 60 → h > n → ¬ h ≤ 60) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SixtyHouses
