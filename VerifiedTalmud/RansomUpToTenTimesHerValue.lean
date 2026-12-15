import VerifiedTalmud.Catalog
/-! 52a:16. The number counts the occasions she was taken captive. The first time he must redeem her; from then on it is his choice. Rabban Shimon ben Gamliel, taken as the Tanna Rabban Shimon ben Gamliel (ii) since he speaks in a baraita, opens a dissent whose words fall in the next paragraph and are not modeled here. The numbers are the ransom demanded and her value. The baraita speaks of a demand of up to ten times her value; anything more lies beyond the case it states. -/
namespace Talmud.RansomUpToTenTimesHerValue
open Catalog

def words : List String := ["תנו", "רבנן", "נשבית", "והיו", "מבקשין", "ממנו", "עד", "עשרה", "בדמיה", "פעם", "ראשונה", "פודה", "מכאן", "ואילך", "רצה", "פודה", "רצה", "אינו", "פודה", "רבן", "שמעון", "בן", "גמליאל", "אומר"]

abbrev mustRedeem (occasion : Nat) : Bool := occasion == 1
abbrev withinRansom (ransom worth : Nat) : Bool := decide (ransom ≤ 10 * worth)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 19).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 7 = ["פעם", "ראשונה", "פודה", "מכאן", "ואילך", "רצה", "פודה"]) ∧
    (mustRedeem n = true ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [mustRedeem]

theorem consequence (w : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 6 = ["והיו", "מבקשין", "ממנו", "עד", "עשרה", "בדמיה"]) ∧
    (withinRansom (10 * w) w = true ∧ withinRansom (10 * w + 1) w = false) := by
  refine ⟨by decide, ?_⟩
  simp [withinRansom]

end Talmud.RansomUpToTenTimesHerValue
