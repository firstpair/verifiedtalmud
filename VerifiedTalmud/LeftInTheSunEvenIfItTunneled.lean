import VerifiedTalmud.Catalog
/-! 56a:21–22. The flags mark an animal left in the sun, a weak wall and tunneling out. Rabbah holds him liable even if it tunneled. The flags mark a sound wall and tunneling. With a weak wall that was tunneled the case would begin in negligence and end in accident; leaving it in the sun makes the whole case negligent. -/
namespace Talmud.LeftInTheSunEvenIfItTunneled
open Catalog

def paragraph21 : List String := ["אלא", "מתני'", "בכותל", "בריא", "ואפילו", "לא", "חתרה", "וכי", "איתמר", "דרבה", "אסיפא", "איתמר", "הניחה", "בחמה", "או", "שמסרה", "לחרש", "שוטה", "וקטן", "ויצתה", "והזיקה", "חייב", "אמר", "רבה", "ואפי'", "חתרה"]
def paragraph22 : List String := ["לא", "מבעיא", "היכא", "דלא", "חתרה", "דכולה", "בפשיעה", "הוא", "אלא", "אפי'", "חתרה", "נמי", "מהו", "דתימא", "הויא", "לה", "תחילתו", "בפשיעה", "וסופו", "באונס", "קמ\"ל", "דכולה", "פשיעה", "היא"]

def words : List String := paragraph21 ++ paragraph22
abbrev liable (leftInSun weakWall tunneled : Bool) := leftInSun || (weakWall && !tunneled)
abbrev startNegligent (sound tunneled : Bool) := !sound && tunneled

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 4 = ["אמר", "רבה", "ואפי'", "חתרה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 24).take 2 = ["ואפי'", "חתרה"]) ∧
    (liable true t t = true ∧ liable false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 47).take 3 = ["דכולה", "פשיעה", "היא"]) ∧
    (startNegligent false true = true ∧ startNegligent true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LeftInTheSunEvenIfItTunneled
