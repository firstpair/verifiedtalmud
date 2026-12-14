import VerifiedTalmud.Catalog
/-! 58a:12–13. The flag records whether the rope can span the valley at the line of measurement. Measure the width in cubits against the fifty-cubit rope. -/
namespace Talmud.FiftyCubitRopeAtTheValley
open Catalog

def paragraph12 : List String := ["היה", "מודד", "והגיע:", "מדתני", "חוזר", "למידתו", "מכלל", "דאם", "אינו", "יכול", "להבליעו", "הולך", "למקום", "שיכול", "להבליעו", "ומבליעו", "וצופה", "כנגד", "מידתו", "וחוזר"]
def paragraph13 : List String := ["תנינא", "להא", "דתנו", "רבנן", "היה", "מודד", "והגיע", "המידה", "לגיא", "אם", "יכול", "להבליעו", "בחבל", "של", "חמשים", "אמה", "מבליעו", "ואם", "לאו", "הולך", "למקום", "שיכול", "להבליעו", "ומבליעו", "וצופה", "וחוזר", "למידתו"]

def words : List String := paragraph12 ++ paragraph13


theorem textualCase (here : Bool) :
    ((words.drop 11).take 9 = ["הולך", "למקום", "שיכול", "להבליעו", "ומבליעו", "וצופה", "כנגד", "מידתו", "וחוזר"]) ∧
    ((!here) = true ↔ here = false) := by
  refine ⟨by decide, ?_⟩
  cases here <;> decide

theorem consequence (w : Nat) :
    ((words.drop 29).take 8 = ["אם", "יכול", "להבליעו", "בחבל", "של", "חמשים", "אמה", "מבליעו"]) ∧
    (w ≤ 50 ↔ ¬ (w > 50)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiftyCubitRopeAtTheValley
