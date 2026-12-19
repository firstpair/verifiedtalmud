import VerifiedTalmud.Catalog
/-! 92a:12–13. Restrict the comparison to the Mishnah’s corrected reports, one followed by remarriage and the other by levirate marriage. The flag records the text’s mamzer classification for the two periods. In the third case he was alive at the time of the report and died later. Only this correction changes the stated classification between the two periods. -/
namespace Talmud.ReversalOfDeathReports
open Catalog

def paragraph12 : List String := ["מתני׳", "האשה", "שהלך", "בעלה", "ובנה", "למדינת", "הים", "ובאו", "ואמרו", "לה", "מת", "בעליך", "ואח\"כ", "מת", "בנך", "ונשאת", "ואחר", "כך", "אמרו", "לה", "חילוף", "היו", "הדברים", "תצא", "והולד", "ראשון", "ואחרון", "ממזר"]
def paragraph13 : List String := ["אמרו", "לה", "מת", "בנך", "ואח\"כ", "מת", "בעליך", "ונתייבמה", "ואח\"כ", "אמרו", "לה", "חילוף", "היו", "הדברים", "תצא", "והולד", "ראשון", "ואחרון", "ממזר", "אמרו", "לה", "מת", "בעליך", "וניסת", "ואח\"כ", "אמרו", "לה", "קיים", "היה", "ומת", "תצא", "והולד", "ראשון", "ממזר", "והאחרון", "אינו", "ממזר"]

def words : List String := paragraph12 ++ paragraph13
inductive Report where
  | husbandFirst | childFirst | premature
  deriving DecidableEq
def classification (later : Bool) (r : Report) :=
  if later && r == .premature then false else true

theorem textualCase (later : Bool) :
    ((words.drop 10).take 6 = ["מת", "בעליך", "ואח\"כ", "מת", "בנך", "ונשאת"] ∧
     (words.drop 20).take 8 = ["חילוף", "היו", "הדברים", "תצא", "והולד", "ראשון", "ואחרון", "ממזר"] ∧
     (words.drop 30).take 6 = ["מת", "בנך", "ואח\"כ", "מת", "בעליך", "ונתייבמה"] ∧
     (words.drop 39).take 8 = ["חילוף", "היו", "הדברים", "תצא", "והולד", "ראשון", "ואחרון", "ממזר"]) ∧
    (classification later .husbandFirst = classification later .childFirst ∧ classification later .childFirst = true) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem consequence (r : Report) :
    ((words.drop 55).take 3 = ["קיים", "היה", "ומת"] ∧
     (words.drop 59).take 6 = ["והולד", "ראשון", "ממזר", "והאחרון", "אינו", "ממזר"]) ∧
    (classification false r ≠ classification true r ↔ r = .premature) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReversalOfDeathReports
