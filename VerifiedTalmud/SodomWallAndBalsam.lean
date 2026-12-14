import VerifiedTalmud.Catalog
/-! 109a:13–14. The flags record that the victim was a man of means and that a leaning wall was pushed onto him. The flags record that balsam was deposited with the victim and that its scent was later followed to his treasury. -/
namespace Talmud.SodomWallAndBalsam
open Catalog

def paragraph13 : List String := ["דרש", "רבא", "מאי", "דכתיב", "(תהלים", "סב,", "ד)", "עד", "אנה", "תהותתו", "על", "איש", "תרצחו", "כולכם", "כקיר", "נטוי", "גדר", "הדחויה", "מלמד", "שהיו", "נותנין", "עיניהן", "בבעלי", "ממון", "ומושיבין", "אותו", "אצל", "קיר", "נטוי", "ודוחין", "אותו", "עליו", "ובאים", "ונוטלין", "את", "ממונו"]
def paragraph14 : List String := ["דרש", "רבא", "מאי", "דכתיב", "(איוב", "כד,", "טז)", "חתר", "בחשך", "בתים", "יומם", "חתמו", "למו", "לא", "(ראו)", "[ידעו]", "אור", "מלמד", "שהיו", "נותנים", "עיניהם", "בבעלי", "ממון", "ומפקידים", "אצלו", "אפרסמון", "ומניחים", "אותו", "בבית", "גנזיהם", "לערב", "באים", "ומריחין", "אותו", "ככלב", "שנא'", "(תהלים", "נט,", "ז)", "ישובו", "לערב", "יהמו", "ככלב", "ויסובבו", "עיר", "ובאים", "וחותרים", "שם", "ונוטלין", "אותו", "ממון"]

def words : List String := paragraph13 ++ paragraph14
abbrev robbedByWall (wealthy pushedWall : Bool) := wealthy && pushedWall
abbrev robbedByScent (deposited sniffedOut : Bool) := deposited && sniffedOut

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["דרש", "רבא"]) else
  false

theorem textualCase (w p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 24).take 8 = ["ומושיבין", "אותו", "אצל", "קיר", "נטוי", "ודוחין", "אותו", "עליו"]) ∧
    (robbedByWall w p = true ↔ w = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (d s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 59).take 3 = ["ומפקידים", "אצלו", "אפרסמון"]) ∧
    (robbedByScent d s = true ↔ d = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.SodomWallAndBalsam
