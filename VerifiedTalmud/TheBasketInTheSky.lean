import VerifiedTalmud.Catalog
/-! 74a:6. For the guide’s account in Rabba bar bar Ḥana’s story, divide one turn into twenty-four equal steps. Put the basket at the starting window. At any intermediate step it has moved out of that position. Assume the basket stays in the moving window. Periodicity returns it after one full turn from any starting position. This is an internal model of the story. -/
namespace Talmud.TheBasketInTheSky
open Catalog

def words : List String := ["אמר", "לי", "תא", "אחוי", "לך", "היכא", "דנשקי", "ארעא", "ורקיעא", "אהדדי", "שקלתא", "לסילתאי", "אתנחתא", "בכוותא", "דרקיעא", "אדמצלינא", "בעיתיה", "ולא", "אשכחיתה", "אמינא", "ליה", "איכא", "גנבי", "הכא", "אמר", "לי", "האי", "גלגלא", "דרקיעא", "הוא", "דהדר", "נטר", "עד", "למחר", "הכא", "ומשכחת", "לה"]
def context73bp10 : List String := ["ואמר", "רבה", "בר", "בר", "חנה", "זימנא", "חדא", "הוה", "קא", "אזלינן", "במדברא", "ואיתלוי", "בהדן", "ההוא", "טייעא", "דהוה", "שקיל", "עפרא", "ומורח", "ליה", "ואמר", "הא", "אורחא", "לדוכתא", "פלן", "והא", "אורחא", "לדוכתא", "פלן", "אמרי'", "ליה", "כמה", "מרחקינן", "ממיא", "ואמר", "לן", "הבו", "לי", "עפרא", "יהיבנן", "ליה", "ואמר", "לן", "תמני", "פרסי", "תנינן", "ויהבינן", "ליה", "אמר", "לן", "דמרחקינן", "תלתא", "פרסי", "אפכית", "ליה", "ולא", "יכילית", "ליה"]


def position (t : Nat) := t % 24

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((context73bp10.drop 0).take 5 = ["ואמר", "רבה", "בר", "בר", "חנה"]) else
  false

theorem missing (t : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 12).take 3 = ["אתנחתא", "בכוותא", "דרקיעא"] ∧
     (words.drop 16).take 3 = ["בעיתיה", "ולא", "אשכחיתה"]) ∧
    (0 < t → t < 24 → position t ≠ position 0) := by
  refine ⟨by decide, ?_⟩
  unfold position
  omega

theorem tomorrow (t : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 26).take 11 = ["האי", "גלגלא", "דרקיעא", "הוא", "דהדר", "נטר", "עד", "למחר", "הכא", "ומשכחת", "לה"]) ∧
    (position (t+24) = position t) := by
  refine ⟨by decide, ?_⟩
  unfold position
  omega

end Talmud.TheBasketInTheSky
