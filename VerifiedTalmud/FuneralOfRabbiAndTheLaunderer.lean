import VerifiedTalmud.Catalog
/-! 103b:4. First flag: present at the funeral; second: the launderer who came to him every day. Everyone present was destined for the World-to-Come. He was not present, but a second Divine Voice included him as well. -/
namespace Talmud.FuneralOfRabbiAndTheLaunderer
open Catalog

def words : List String := ["ההוא", "יומא", "דאשכבתיה", "דרבי", "נפקא", "בת", "קלא", "ואמרה", "כל", "דהוה", "באשכבתיה", "דרבי", "מזומן", "הוא", "לחיי", "העוה\"ב", "ההוא", "כובס", "כל", "יומא", "הוה", "אתי", "קמיה", "ההוא", "יומא", "לא", "אתא", "כיון", "דשמע", "הכי", "סליק", "לאיגרא", "ונפל", "לארעא", "ומית", "יצתה", "בת", "קול", "ואמרה", "אף", "ההוא", "כובס", "מזומן", "הוא", "לחיי", "העולם", "הבא:"]

abbrev destined (present launderer : Bool) : Bool := present || launderer

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 2 = ["באשכבתיה", "דרבי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 8 = ["כל", "דהוה", "באשכבתיה", "דרבי", "מזומן", "הוא", "לחיי", "העוה\"ב"]) ∧
    (destined true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 39).take 5 = ["אף", "ההוא", "כובס", "מזומן", "הוא"]) ∧
    (destined false true = true ∧ destined false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FuneralOfRabbiAndTheLaunderer
