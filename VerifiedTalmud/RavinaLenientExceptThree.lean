import VerifiedTalmud.Catalog
/-! 74b:7–8. It is permitted even with the opening facing up; on the lenient view the position of the opening does not matter. Throughout the Torah it follows Ravina, who is lenient, except in these three items, where Ravina is the stringent one and the halakha follows Rav Aḥa’s leniency: either way the ruling is lenient. Rav Aḥa is not modeled because several catalog entries fit him. -/
namespace Talmud.RavinaLenientExceptThree
open Catalog

def paragraph7 : List String := ["האי", "מולייתא", "מאן", "דאסר", "אפילו", "פומא", "לתחת", "ומאן", "דשרי", "אפילו", "פומא", "לעיל", "והילכתא", "מולייתא", "שרי", "אפילו", "פומא", "לעיל"]
def paragraph8 : List String := ["אומצא", "ביעי", "ומיזרקי", "פליגי", "בה", "רב", "אחא", "ורבינא", "בכל", "התורה", "כולה", "רב", "אחא", "לחומרא", "ורבינא", "לקולא", "והילכתא", "כרבינא", "לקולא", "לבר", "מהני", "תלת", "דרב", "אחא", "לקולא", "ורבינא", "לחומרא", "והלכתא", "כרב", "אחא", "לקולא"]

def words : List String := paragraph7 ++ paragraph8
abbrev permittedStuffed (openingUp lenientView : Bool) := lenientView || !openingUp
abbrev ruledLenient (exceptionItem ravinaLenient : Bool) := if exceptionItem then !ravinaLenient else ravinaLenient

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 25).take 1 = ["ורבינא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 12).take 6 = ["והילכתא", "מולייתא", "שרי", "אפילו", "פומא", "לעיל"]) ∧
    (permittedStuffed o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 34).take 6 = ["והילכתא", "כרבינא", "לקולא", "לבר", "מהני", "תלת"]) ∧
    (ruledLenient e (!e) = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RavinaLenientExceptThree
