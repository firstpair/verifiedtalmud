import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:17–20. Rav Aḥa of Difti objects that he does. The flags mark taking the item and paying for it. Ravina, to whom he speaks, is not linked, since which Ravina is meant is not settled. People take it to forbid taking without payment, so a bailee who pays does not suspect himself of it and may take the oath. -/
namespace Talmud.CovetingMeansTakingWithoutPaying
open Catalog

def paragraph17 : List String := ["אלא", "הא", "דאמר", "רב", "הונא", "משביעין", "אותו", "שבועה", "שאינה", "ברשותו", "נימא", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]
def paragraph18 : List String := ["התם", "נמי", "מורה", "ואמר", "דמי", "קא", "יהבנא", "ליה"]
def paragraph19 : List String := ["אמר", "ליה", "רב", "אחא", "מדיפתי", "לרבינא", "והא", "קא", "עבר", "על", "לאו", "(שמות", "כ,", "יג)", "דלא", "תחמוד"]
def paragraph20 : List String := ["לא", "תחמוד", "לאינשי", "בלא", "דמי", "משמע", "להו"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev violatesCovet (tookItem paid : Bool) := tookItem && !paid

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 26).take 3 = ["רב", "אחא", "מדיפתי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 30).take 5 = ["והא", "קא", "עבר", "על", "לאו"]) ∧
    (violatesCovet t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 40).take 7 = ["לא", "תחמוד", "לאינשי", "בלא", "דמי", "משמע", "להו"]) ∧
    (violatesCovet t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CovetingMeansTakingWithoutPaying
