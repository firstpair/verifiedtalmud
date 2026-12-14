import VerifiedTalmud.Catalog
/-! 56a:18–19. Rabba: only where the animal tunneled out. The first flag says the wall was weak, the second that the animal tunneled; with a sound wall he is exempt in any case. With a weak wall, tunneling is a case that began in negligence and ended in accident. The model exempts it, which fits the view that such a case is exempt; on the view that it is liable, the owner would be liable whether or not the animal tunneled. -/
namespace Talmud.RabbaTunneledPen
open Catalog

def paragraph18 : List String := ["נפרצה", "בלילה", "או", "שפרצוה", "לסטים", "כו':", "אמר", "רבה", "והוא", "שחתרה"]
def paragraph19 : List String := ["אבל", "לא", "חתרה", "מאי", "חייב", "היכי", "דמי", "אילימא", "בכותל", "בריא", "כי", "לא", "חתרה", "אמאי", "חייב", "מאי", "ה\"ל", "למעבד", "אלא", "בכותל", "רעוע", "כי", "חתרה", "אמאי", "פטור", "תחלתו", "בפשיעה", "וסופו", "באונס", "הוא"]

def words : List String := paragraph18 ++ paragraph19
abbrev ownerLiable (weakWall tunneled : Bool) : Bool := weakWall && !tunneled
abbrev liableOnStrictView (weakWall tunneled : Bool) : Bool := weakWall

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 3 = ["אמר", "רבה", "והוא"]) else
  false

theorem textualCase (w t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 6).take 4 = ["אמר", "רבה", "והוא", "שחתרה"]) ∧
    (ownerLiable w true = false ∧ ownerLiable false t = false ∧ ownerLiable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 35).take 5 = ["תחלתו", "בפשיעה", "וסופו", "באונס", "הוא"]) ∧
    (ownerLiable true true = false ∧ liableOnStrictView true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbaTunneledPen
