import VerifiedTalmud.Catalog
/-! 3b:4–5. Rav Naḥman bar Yitzḥak says it is reasonable that the measures include the plaster, else the mishna would state the bare measure; anyone the model marks as so reasoning is he. The Gemara answers that half-handbreadths are listed because they combine; counted in half-handbreadths each brick gives three, and two equal shares give twice as much. -/
namespace Talmud.RavNahmanBarYitzhakOnPlaster
open Catalog

def paragraph4 : List String := ["איבעיא", "להו", "הן", "וסידן", "או", "דילמא", "הן", "בלא", "סידן", "אמר", "רב", "נחמן", "בר", "יצחק", "מסתברא", "הן", "וסידן", "דאי", "ס\"ד", "הן", "בלא", "סידן", "ליתנייה", "לשיעוריה", "אלא", "לאו", "ש\"מ", "הן", "וסידן", "לא", "לעולם", "אימא", "לך", "הן", "בלא", "סידן", "וכיון", "דלא", "הוי", "טפח", "לא", "תני"]
def paragraph5 : List String := ["והא", "קתני", "בלבינין", "זה", "נותן", "טפח", "ומחצה", "וזה", "נותן", "טפח", "ומחצה", "התם", "חזי", "לאיצטרופי"]

def words : List String := paragraph4 ++ paragraph5
abbrev halves (first second : Nat) : Nat := first + second
abbrev reasoned (p : Person) : Bool := decide (p = «rav-nahman-b-yitzhak»)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 11).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 14).take 3 = ["מסתברא", "הן", "וסידן"]) ∧
    (∀ p : Person, reasoned p = true → p = «rav-nahman-b-yitzhak») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (a : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 45).take 4 = ["זה", "נותן", "טפח", "ומחצה"]) ∧
    (halves 3 3 = 6 ∧ halves a a = 2 * a) := by
  refine ⟨by decide, ?_⟩
  unfold halves
  omega

end Talmud.RavNahmanBarYitzhakOnPlaster
