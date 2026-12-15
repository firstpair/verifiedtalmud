import VerifiedTalmud.Catalog
/-! 10b:10–11. “Her kings”, not all her kings; “all her leaders”, not all her officers. The flags mark a king of Edom and one excluded by the wording; an excluded king is not among them. The baraita excludes Antoninus son of Asveirus from “her kings” and Ketia bar Shalom from “all her officers”. The second argument marks the clause about kings. -/
namespace Talmud.HerKingsButNotAllHerKings
open Catalog

def paragraph10 : List String := ["א\"ל", "והכתיב", "(יחזקאל", "לב,", "כט)", "שמה", "אדום", "מלכיה", "וכל", "נשיאיה", "א\"ל", "מלכיה", "ולא", "כל", "מלכיה", "כל", "נשיאיה", "ולא", "כל", "שריה"]
def paragraph11 : List String := ["תניא", "נמי", "הכי", "מלכיה", "ולא", "כל", "מלכיה", "כל", "נשיאיה", "ולא", "כל", "שריה", "מלכיה", "ולא", "כל", "מלכיה", "פרט", "לאנטונינוס", "בן", "אסוירוס", "כל", "נשיאיה", "ולא", "כל", "שריה", "פרט", "לקטיעה", "בר", "שלום"]

def words : List String := paragraph10 ++ paragraph11
abbrev inGehenna (isKing excluded : Bool) : Bool := isKing && !excluded
abbrev excepted (p : Person) (isKing : Bool) : Bool := if isKing then decide (p = «antoninus1») else decide (p = «ketiya-b-shalom»)

def inPassage (p : Person) : Bool :=
  if p = «antoninus1» then decide ((words.drop 37).take 3 = ["לאנטונינוס", "בן", "אסוירוס"]) else
  if p = «ketiya-b-shalom» then decide ((words.drop 46).take 3 = ["לקטיעה", "בר", "שלום"]) else
  false

theorem textualCase  :
    (inPassage «antoninus1» = true ∧
     inPassage «ketiya-b-shalom» = true ∧
     (words.drop 5).take 5 = ["שמה", "אדום", "מלכיה", "וכל", "נשיאיה"]) ∧
    (inGehenna true true = false ∧ inGehenna true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «antoninus1» = true ∧
     inPassage «ketiya-b-shalom» = true ∧
     (words.drop 45).take 4 = ["פרט", "לקטיעה", "בר", "שלום"]) ∧
    (excepted «antoninus1» true = true ∧ excepted «ketiya-b-shalom» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerKingsButNotAllHerKings
