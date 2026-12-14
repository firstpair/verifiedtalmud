import VerifiedTalmud.Catalog
/-! 20a:18–19. The second flag marks a woman forbidden only by a simple prohibition, the case Rav derives from the verse. For those liable to excision the general rule applies and fitness for levirate marriage decides. -/
namespace Talmud.HalitzahWithoutYibbum
open Catalog

def paragraph18 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "אמר", "קרא", "(דברים", "כה,", "ז)", "ועלתה", "יבמתו", "השערה", "שאין", "ת\"ל", "יבמתו", "מה", "תלמוד", "לומר", "יבמתו", "יש", "לך", "יבמה", "אחת", "שעולה", "לחליצה", "ואינה", "עולה", "לייבום", "ואיזו", "זו", "חייבי", "לאוין"]
def paragraph19 : List String := ["ואימא", "חייבי", "כריתות", "אמר", "קרא", "(דברים", "כה,", "ז)", "אם", "לא", "יחפוץ", "האיש", "לקחת", "הא", "חפץ", "מייבם", "כל", "העולה", "לייבום", "עולה", "לחליצה", "וכל", "שאין", "עולה", "לייבום", "אינו", "עולה", "לחליצה"]

def words : List String := paragraph18 ++ paragraph19
abbrev halitzah (fitForYibbum prohibitionOnly : Bool) := fitForYibbum || prohibitionOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 2).take 1 = ["גידל"]) else
  if p = «rav» then decide ((words.drop 3).take 4 = ["אמר", "רב", "אמר", "קרא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 5 = ["שעולה", "לחליצה", "ואינה", "עולה", "לייבום"]) ∧
    (halitzah false l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 54).take 7 = ["וכל", "שאין", "עולה", "לייבום", "אינו", "עולה", "לחליצה"]) ∧
    (halitzah f false = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HalitzahWithoutYibbum
