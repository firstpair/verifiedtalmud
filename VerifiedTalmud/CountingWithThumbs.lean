import VerifiedTalmud.Catalog
/-! 110a:13–14. He holds his two thumbs and says “you and I are three”: two thumbs and himself make an odd number, three. If he hears “four”, he answers “five”, one more than what he heard. The first flag marks meeting witches, the second that the formula is the one the chief of witches told Ameimar; one says that incantation when both hold. -/
namespace Talmud.CountingWithThumbs
open Catalog

def paragraph13 : List String := ["ואי", "אישתלי", "ואיקרי", "ונפק", "מאי", "תקנתיה", "לינקוט", "זקפא", "דידיה", "דימיניה", "בידא", "דשמאליה", "וזקפא", "דשמאליה", "בידא", "דימיניה", "ונימא", "הכי", "אתון", "ואנא", "הא", "תלתא", "ואי", "שמיע", "ליה", "דאמר", "אתון", "ואנא", "הא", "ארבעה", "נימא", "ליה", "אתון", "ואנא", "הא", "חמשה", "ואי", "שמיע", "ליה", "דאמר", "אתון", "ואנא", "הא", "שיתא", "נימא", "ליה", "אתון", "ואנא", "הא", "שבעה", "הוה", "עובדא", "עד", "מאה", "וחד", "ופקע", "שידא"]
def paragraph14 : List String := ["אמר", "אמימר", "אמרה", "לי", "רישתינהי", "דנשים", "כשפניות", "האי", "מאן", "דפגע", "בהו", "בנשים", "כשפניות", "נימא", "הכי", "חרי", "חמימי", "בדיקולא", "בזייא", "לפומייכו", "נשי", "דחרשייא", "קרח", "קרחייכי", "פרח", "פרחייכי"]

def words : List String := paragraph13 ++ paragraph14
abbrev countAloud (thumbs self : Nat) := thumbs + self
abbrev answerTo (heard : Nat) := heard + 1
abbrev saysIncantation (meetsWitches taughtByChief : Bool) := meetsWitches && taughtByChief

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 57).take 2 = ["אמר", "אמימר"]) else
  false

theorem textualCase (t s : Nat) :
    (inPassage «amemar» = true ∧
     (words.drop 18).take 4 = ["אתון", "ואנא", "הא", "תלתא"]) ∧
    (t = 2 → s = 1 → countAloud t s = 3 ∧ answerTo 4 = 5) := by
  refine ⟨by decide, ?_⟩
  unfold countAloud answerTo
  omega

theorem consequence (m : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 64).take 8 = ["האי", "מאן", "דפגע", "בהו", "בנשים", "כשפניות", "נימא", "הכי"]) ∧
    (saysIncantation m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CountingWithThumbs
