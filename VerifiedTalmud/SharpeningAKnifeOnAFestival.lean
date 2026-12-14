import VerifiedTalmud.Catalog
/-! 28b:1–2. The first flag marks what the law permits, the second whether it is taught publicly. The halakha permits sharpening, but it is not taught. His teacher passed the knife over a millstone; had the ruling been taught publicly, he would have said he was sharpening it. -/
namespace Talmud.SharpeningAKnifeOnAFestival
open Catalog

def paragraph1 : List String := ["מעבר", "לסכינא", "אפומא", "דדקולא", "ואמרי", "ליה", "לחדדה", "קא", "עביד", "מר", "או", "להעביר", "שמנוניתה", "ואמר", "לי", "להעביר", "שמנוניתה", "וחזיתי", "לדעתיה", "דלחדדה", "קא", "עביד", "וקסבר", "הלכה", "ואין", "מורין", "כן"]
def paragraph2 : List String := ["ואמר", "אביי", "הוה", "קאימנא", "קמיה", "דמר", "והוה", "קא", "מעבר", "סכינא", "אשפתא", "דרחיא", "ואמרי", "ליה", "לחדדה", "קא", "בעי", "מר", "או", "להעביר", "שמנוניתה", "ואמר", "לי", "להעביר", "שמנוניתה", "וחזיתי", "לדעתיה", "דלחדדה", "קא", "עביד", "וקסבר", "הלכה", "ואין", "מורין", "כן"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayAnswerSharpen (permittedByLaw teachPublicly : Bool) := permittedByLaw && teachPublicly

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 27).take 3 = ["ואמר", "אביי", "הוה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["מעבר", "לסכינא", "אפומא", "דדקולא"]) ∧
    (mayAnswerSharpen p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 2 = ["אשפתא", "דרחיא"]) ∧
    (mayAnswerSharpen true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharpeningAKnifeOnAFestival
