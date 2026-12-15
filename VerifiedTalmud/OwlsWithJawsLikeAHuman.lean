import VerifiedTalmud.Catalog
/-! 23a:22–23. Owls have jaws like a human, so even the Rabbis, who reject Rabbi Meir's view for animals, count such a form as a birth. The first flag is that Rabbi Meir's view is followed; the second that the form has human-like jaws. If an animal born of a woman is a full offspring for Rabbi Meir, and its father accepted betrothal for it, the practical difference is whether the man is then forbidden to its sister. The first flag is that the animal counts as an offspring; the second that betrothal was accepted. -/
namespace Talmud.OwlsWithJawsLikeAHuman
open Catalog

def paragraph22 : List String := ["ומ\"ש", "קריא", "וקיפופא", "מבהמה", "וחיה", "הואיל", "ויש", "להן", "לסתות", "כאדם"]
def paragraph23 : List String := ["בעא", "מיניה", "רבי", "ירמיה", "מר'", "זירא", "לר\"מ", "דאמר", "בהמה", "במעי", "אשה", "ולד", "מעליא", "הוא", "קבל", "בה", "אביה", "קידושין", "מהו", "למאי", "נפקא", "מינה", "לאיתסורי", "באחותה"]

def words : List String := paragraph22 ++ paragraph23
abbrev birthImpure (meirView humanJaws : Bool) : Bool := meirView || humanJaws
abbrev sisterForbidden (fullOffspring betrothed : Bool) : Bool := fullOffspring && betrothed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 12).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 15).take 1 = ["זירא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 5).take 5 = ["הואיל", "ויש", "להן", "לסתות", "כאדם"]) ∧
    (birthImpure false true = true ∧ birthImpure m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 32).take 2 = ["לאיתסורי", "באחותה"]) ∧
    (sisterForbidden true true = true ∧ sisterForbidden false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OwlsWithJawsLikeAHuman
