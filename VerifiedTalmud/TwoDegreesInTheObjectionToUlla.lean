import VerifiedTalmud.Catalog
/-! 34b:9–10. In Hamnuna’s objection to Ulla, the coordinates track disqualification of teruma and further transmission through it. The short name Hamnuna is not disambiguated. The second degree supplies a counterexample. Both degrees in this comparison affect the teruma itself. -/
namespace Talmud.TwoDegreesInTheObjectionToUlla
open Catalog

def paragraph9 : List String := ["איתיביה", "רב", "המנונא", "לעולא", "הראשון", "שבחולין", "טמא", "ומטמא", "והשני", "פוסל", "ואינו", "מטמא", "והשלישי", "נאכל", "בנזיד", "הדמע"]
def paragraph10 : List String := ["ואי", "אמרת", "נפסל", "גופו", "מלאכול", "בתרומה", "ספינן", "ליה", "מידי", "דפסיל", "ליה", "לגופיה", "אמר", "ליה", "הנח", "לנזיד", "הדמע"]

def words : List String := paragraph9 ++ paragraph10
abbrev effects (first : Bool) := (true,first)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 1 = ["לעולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 4).take 4 = ["הראשון", "שבחולין", "טמא", "ומטמא"] ∧
     (words.drop 8).take 4 = ["והשני", "פוסל", "ואינו", "מטמא"]) ∧
    (effects true = (true,true) ∧ effects false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 8).take 4 = ["והשני", "פוסל", "ואינו", "מטמא"]) ∧
    ((effects f).1 = true ∧ (effects false).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TwoDegreesInTheObjectionToUlla
