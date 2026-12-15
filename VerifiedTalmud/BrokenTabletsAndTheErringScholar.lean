import VerifiedTalmud.Catalog
/-! 99b:1–2. The first flag marks a pause in Torah study, the second that it is for a mitzva. God praised Moses for breaking the tablets; a pause for a mitzva counts as a foundation of Torah. The first flag marks a Torah scholar, the second that he sinned. Reish Lakish rules that he is not disgraced in public, learning it from “cover it like the night”. -/
namespace Talmud.BrokenTabletsAndTheErringScholar
open Catalog

def paragraph1 : List String := ["שביטולה", "של", "תורה", "זהו", "יסודה", "דכתיב", "(שמות", "לד,", "א)", "אשר", "שברת", "אמר", "לו", "הקב\"ה", "למשה", "יישר", "כחך", "ששברת"]
def paragraph2 : List String := ["ואמר", "ריש", "לקיש", "תלמיד", "חכם", "שסרח", "אין", "מבזין", "אותו", "בפרהסיא", "שנאמר", "(הושע", "ד,", "ה)", "וכשלת", "היום", "וכשל", "גם", "נביא", "עמך", "לילה", "כסהו", "כלילה"]

def words : List String := paragraph1 ++ paragraph2
abbrev isFoundation (paused forMitzva : Bool) : Bool := paused && forMitzva
abbrev disgracePublicly (scholar sinned : Bool) : Bool := sinned && !scholar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 3 = ["ואמר", "ריש", "לקיש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 3 = ["יישר", "כחך", "ששברת"]) ∧
    (isFoundation true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 4 = ["אין", "מבזין", "אותו", "בפרהסיא"]) ∧
    (disgracePublicly true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BrokenTabletsAndTheErringScholar
