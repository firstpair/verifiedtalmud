import VerifiedTalmud.Catalog
/-! 34b:13–15. With the dung of an ox to be stoned she is betrothed; with dung of calves of idolatry she is not. Plain Rav Aḥadvoi citing Rav is taken as Rav Aḥadvoi bar Ami, Rav’s student. “Its flesh shall not be eaten” bans only the flesh, so its dung is permitted; of idolatry it says “nothing shall cleave to your hand”. Without that limit, the ox’s dung would be barred too. -/
namespace Talmud.BetrothalWithDungOfStonedOx
open Catalog

def paragraph13 : List String := ["א\"ר", "יהודה", "שאל", "ר'", "ישמעאל:", "אמר", "רב", "אחדבוי", "אמר", "רב", "המקדש", "בפרש", "שור", "הנסקל", "מקודשת", "בפרש", "עגלי", "עבודת", "כוכבים", "אינה", "מקודשת", "איבעית", "אימא", "סברא", "ואב\"א", "קרא"]
def paragraph14 : List String := ["איבעית", "אימא", "סברא", "גבי", "עגלי", "עבודת", "כוכבים", "ניחא", "ליה", "בנפחיה", "אבל", "גבי", "שור", "הנסקל", "לא", "ניחא", "ליה", "בנפחיה"]
def paragraph15 : List String := ["איבעית", "אימא", "קרא", "כתיב", "הכא", "(דברים", "יג,", "יח)", "לא", "ידבק", "בידך", "מאומה", "וכתיב", "התם", "(שמות", "כא,", "כח)", "סקול", "יסקל", "השור", "ולא", "יאכל", "את", "בשרו", "בשרו", "אסור", "הא", "פרשו", "מותרת"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev betrothalValid (fromIdolatry onlyFleshBanned : Bool) : Bool := !fromIdolatry && onlyFleshBanned

def inPassage (p : Person) : Bool :=
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 6).take 2 = ["רב", "אחדבוי"]) else
  if p = «rav» then decide ((words.drop 5).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["המקדש", "בפרש", "שור", "הנסקל", "מקודשת"]) ∧
    (betrothalValid false true = true ∧ betrothalValid true x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    (inPassage «rav-achadvoi-b-ami» = true ∧
     inPassage «rav» = true ∧
     (words.drop 68).take 5 = ["בשרו", "אסור", "הא", "פרשו", "מותרת"]) ∧
    (betrothalValid false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalWithDungOfStonedOx
