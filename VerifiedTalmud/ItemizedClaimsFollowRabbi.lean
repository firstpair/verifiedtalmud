import VerifiedTalmud.Catalog
/-! 38a:11–13. The first flag is Rabbi’s view, the second that the items are joined by “and”. The mishna repeats the items without “and”, yet still counts a separate oath for each. For Rabbi it makes no difference whether the items are joined by “and”: either way they are itemized. On the other view only a list joined by “and” is itemized. רבי here is Rabbi Yehuda HaNasi, as the English has. -/
namespace Talmud.ItemizedClaimsFollowRabbi
open Catalog

def paragraph11 : List String := ["ת\"ש", "תן", "לי", "פקדון", "ותשומת", "יד", "וגזל", "ואבידה", "תני", "תשומת", "יד", "גזל", "אבידה"]
def paragraph12 : List String := ["ת\"ש", "תן", "לי", "חטין", "ושעורין", "וכוסמין", "תני", "שעורין", "כוסמין"]
def paragraph13 : List String := ["והאי", "תנא", "כל", "הכי", "שביש", "תני", "ואזיל", "אלא", "הא", "מני", "רבי", "היא", "דאמר", "לא", "שנא", "כזית", "כזית", "ולא", "שנא", "כזית", "וכזית", "פרטא", "הוי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev itemized (rabbiView withConjunction : Bool) : Bool := rabbiView || withConjunction

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 32).take 1 = ["רבי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 5 = ["תני", "תשומת", "יד", "גזל", "אבידה"]) ∧
    (itemized true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 30).take 4 = ["הא", "מני", "רבי", "היא"]) ∧
    (itemized false w = w ∧ itemized true false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ItemizedClaimsFollowRabbi
