import VerifiedTalmud.Catalog
/-! 45a:1–2. The first flag marks feet as wide as a goose’s, the second a bowlegged priest. Either blemish disqualifies. The first flag marks fingers joined beyond the joint, the second that they were cut apart. Joined up to the joint he is fit; beyond it, fit once cut. -/
namespace Talmud.WideFeetAndJoinedFingers
open Catalog

def paragraph1 : List String := ["ובעל", "הפיקים", "העיקל", "איזהו", "העיקל", "כל", "שהוא", "מקיף", "פרסותיו", "ואין", "ארכבותיו", "נוקשות", "זו", "לזו", "פיקה", "יוצא", "מגודלו", "עקיבו", "יוצא", "לאחוריו", "פרסותיו", "רחבות", "כשל", "אווז"]
def paragraph2 : List String := ["אצבעותיו", "מורכבות", "זו", "על", "זו", "או", "קלוטות", "למעלה", "עד", "הפרק", "כשר", "למטה", "מן", "הפרק", "וחתכה", "כשר", "היתה", "בה", "יתרת", "וחתכה", "אם", "יש", "בה", "עצם", "פסול", "ואם", "לאו", "כשר"]

def words : List String := paragraph1 ++ paragraph2
abbrev disqualified (wideLikeGoose bowlegged : Bool) : Bool := wideLikeGoose || bowlegged
abbrev fitPriest (beyondJoint cut : Bool) : Bool := !beyondJoint || cut

theorem textualCase (b : Bool) :
    ((words.drop 20).take 4 = ["פרסותיו", "רחבות", "כשל", "אווז"]) ∧
    (disqualified true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    ((words.drop 31).take 9 = ["למעלה", "עד", "הפרק", "כשר", "למטה", "מן", "הפרק", "וחתכה", "כשר"]) ∧
    (fitPriest false c = true ∧ fitPriest true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WideFeetAndJoinedFingers
