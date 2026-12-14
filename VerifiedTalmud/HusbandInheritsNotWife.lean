import VerifiedTalmud.Catalog
/-! 111b:8–10. The first flag marks that the survivor is the husband. Rava answers Abaye’s reading and then offers his own. -/
namespace Talmud.HusbandInheritsNotWife
open Catalog

def paragraph8 : List String := ["והאיש", "את", "אשתו", "וכו':", "מנהני", "מילי", "דתנו", "רבנן", "(במדבר", "כז,", "יא)", "שארו", "זו", "אשתו", "מלמד", "שהבעל", "יורש", "את", "אשתו", "יכול", "אף", "היא", "תירשנו", "תלמוד", "לומר", "(במדבר", "כז,", "יא)", "וירש", "אותה", "הוא", "יורש", "אותה", "ואין", "היא", "יורשת", "אותו"]
def paragraph9 : List String := ["והא", "קראי", "לאו", "הכי", "כתיבי", "אמר", "אביי", "תריץ", "הכי", "ונתתם", "את", "נחלתו", "לקרוב", "אליו", "שארו", "וירש", "אותה"]
def paragraph10 : List String := ["אמר", "רבא", "סכינא", "חריפא", "מפסקא", "קראי", "אלא", "אמר", "רבא", "הכי", "קאמר", "ונתתם", "את", "נחלת", "שארו", "לו", "קא", "סבר", "גורעין", "ומוסיפין", "ודורשין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev inherits (survivorIsHusband spouseLeftProperty : Bool) := survivorIsHusband && spouseLeftProperty
abbrev repliesTo (p : Person) : Option Person := if p = «rava» then some «abaye» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 42).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 54).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 7 = ["הוא", "יורש", "אותה", "ואין", "היא", "יורשת", "אותו"]) ∧
    (inherits true l = l ∧ inherits false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 56).take 4 = ["סכינא", "חריפא", "מפסקא", "קראי"]) ∧
    (repliesTo «rava» = some «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HusbandInheritsNotWife
