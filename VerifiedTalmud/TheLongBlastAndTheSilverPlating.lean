import VerifiedTalmud.Catalog
/-! 27a:9–11. Assume simultaneous starts in whole time units. The longer blast signals the instrument of the day even if the simultaneous sounds are already discernible. Model assembly practice and economy as alternative grounds for silver on fasts. The reply gives festival honor priority in the New Year case. -/
namespace Talmud.TheLongBlastAndTheSilverPlating
open Catalog

def paragraph9 : List String := ["אלא", "למה", "מאריך", "בשופר", "לידע", "שמצות", "היום", "בשופר:"]
def paragraph10 : List String := ["ובתעניות", "בשל", "זכרים", "כפופין", "ופיו", "מצופה", "כסף:", "מאי", "שנא", "התם", "דזהב", "ומ\"ש", "הכא", "דכסף", "איבעית", "אימא", "כל", "כינופיא", "דכסף", "הוא", "דכתיב", "(במדבר", "י,", "ב)", "עשה", "לך", "שתי", "חצוצרות", "כסף", "ואיבעית", "אימא", "התורה", "חסה", "על", "ממונן", "של", "ישראל"]
def paragraph11 : List String := ["התם", "נמי", "נעביד", "דכסף", "אפילו", "הכי", "כבוד", "יו\"ט", "עדיף"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev signal1479 (shofar trumpets : Nat) := trumpets < shofar
abbrev silver1479 (honor assembly economy : Bool) := !honor && (assembly || economy)

theorem textualCase (s t : Nat) :
    ((words.drop 1).take 7 = ["למה", "מאריך", "בשופר", "לידע", "שמצות", "היום", "בשופר:"]) ∧
    (signal1479 s t ↔ 0 < s - t) := by
  refine ⟨by decide, ?_⟩
  unfold signal1479
  omega

theorem consequence (a e : Bool) :
    ((words.drop 24).take 4 = ["כל", "כינופיא", "דכסף", "הוא"] ∧
     (words.drop 39).take 6 = ["התורה", "חסה", "על", "ממונן", "של", "ישראל"] ∧
     (words.drop 49).take 5 = ["אפילו", "הכי", "כבוד", "יו\"ט", "עדיף"]) ∧
    ((silver1479 false a e = true ∧ silver1479 true a e = false) ↔ a = true ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

end Talmud.TheLongBlastAndTheSilverPlating
