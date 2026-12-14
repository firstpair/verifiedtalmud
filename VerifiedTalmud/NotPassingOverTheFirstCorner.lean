import VerifiedTalmud.Catalog
/-! 58b:13–15. The first flag marks deriving the inner altar from the outer one, the view the English assigns to Rabbi Yosei HaGelili; the second marks that the order on the outer altar is fixed. Both sides accept Rami bar Yeḥezkel’s ruling. The first flag marks the corner he reaches first; the second marks permission to pass over a mitzva, which Reish Lakish denies. -/
namespace Talmud.NotPassingOverTheFirstCorner
open Catalog

def paragraph13 : List String := ["לא", "דכולי", "עלמא", "אית", "להו", "דרמי", "בר", "יחזקאל", "והכא", "בהא", "קא", "מיפלגי", "מר", "סבר", "ילפינן", "פנים", "מחוץ", "ומר", "סבר", "לא", "ילפינן", "פנים", "מחוץ"]
def paragraph14 : List String := ["ורבי", "עקיבא", "נהי", "דלא", "יליף", "פנים", "מחוץ", "אי", "בעי", "הכי", "נעביד", "אי", "בעי", "הכי", "נעביד", "אמר", "לך", "רבי", "עקיבא", "מדינא", "בההוא", "קרן", "דפגע", "ברישא", "בההוא", "עביד", "ברישא", "דאמר", "ריש", "לקיש", "אין", "מעבירין", "על", "המצות"]
def paragraph15 : List String := ["ואמאי", "לא", "עביד", "משום", "דכתיב", "ויצא", "אל", "המזבח", "עד", "דנפיק", "מכוליה", "מזבח", "וכיון", "דיהיב", "בההוא", "קרן", "הדר", "אתי", "לההוא", "קרן", "דאיחייב", "למיתב", "ברישא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev sameOrder (derivesInnerFromOuter outerOrderFixed : Bool) := derivesInnerFromOuter && outerOrderFixed
abbrev startsAt (metFirst passingAllowed : Bool) := metFirst || passingAllowed

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((words.drop 5).take 3 = ["דרמי", "בר", "יחזקאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 23).take 3 = ["ורבי", "עקיבא", "נהי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 50).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem textualCase (d o : Bool) :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 5 = ["מר", "סבר", "ילפינן", "פנים", "מחוץ"]) ∧
    (sameOrder d true = d ∧ sameOrder false o = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

theorem consequence (m : Bool) :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 53).take 4 = ["אין", "מעבירין", "על", "המצות"]) ∧
    (startsAt m false = m ∧ startsAt m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NotPassingOverTheFirstCorner
