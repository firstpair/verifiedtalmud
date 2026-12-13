import VerifiedTalmud.Catalog
/-! 19b:11. The question compares two citations. Uniqueness is a test assumption, not a general claim about marriages at different times. -/
namespace Talmud.MichalTwoAttributions
open Catalog

def words : List String := ["כתיב", "(שמואל", "ב", "כא,", "ח)", "ויקח", "המלך", "את", "שני", "בני", "רצפה", "בת", "איה", "אשר", "ילדה", "לשאול", "את", "אדמוני", "ואת", "מפיבושת", "ואת", "חמשת", "בני", "מיכל", "אשר", "ילדה", "לעדריאל", "המחולתי", "וגו'", "וכי", "לעדריאל", "נתנה", "והלא", "לפלטי", "בן", "ליש", "נתנה", "דכתיב", "(שמואל", "א", "כה,", "מד)", "ושאול", "נתן", "את", "מיכל", "בתו", "אשת", "דוד", "לפלטי", "בן", "ליש", "וגו'"]

def attributed (woman man : Person) := woman = «mikhal» ∧ (man = «adriel» ∨ man = «palti-the-son-of-laish»)
def inSecond (father daughter prior recipient : Person) :=
  father = «king-saul» ∧ daughter = «mikhal» ∧ prior = «king-david» ∧ recipient = «palti-the-son-of-laish»

def inPassage (p : Person) : Bool :=
  if p = «mikhal» then decide ((words.drop 23).take 1 = ["מיכל"]) else
  if p = «adriel» then decide ((words.drop 26).take 2 = ["לעדריאל", "המחולתי"]) else
  if p = «palti-the-son-of-laish» then decide ((words.drop 33).take 3 = ["לפלטי", "בן", "ליש"]) else
  if p = «king-david» then decide ((words.drop 47).take 2 = ["אשת", "דוד"]) else
  if p = «king-saul» then decide ((words.drop 42).take 2 = ["ושאול", "נתן"]) else
  false

theorem conflict  :
    (inPassage «mikhal» = true ∧
     inPassage «adriel» = true ∧
     inPassage «palti-the-son-of-laish» = true ∧
     (words.drop 29).take 3 = ["וכי", "לעדריאל", "נתנה"] ∧
     (words.drop 32).take 5 = ["והלא", "לפלטי", "בן", "ליש", "נתנה"]) ∧
    (¬ ∃ man, attributed «mikhal» man ∧ ∀ other, attributed «mikhal» other → other = man) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨m,_,h⟩
  have a := h «adriel» ⟨rfl,Or.inl rfl⟩
  have b := h «palti-the-son-of-laish» ⟨rfl,Or.inr rfl⟩
  have : «adriel» ≠ «palti-the-son-of-laish» := by decide
  exact this (a.trans b.symm)

theorem roles (r : Person) (h : inSecond «king-saul» «mikhal» «king-david» r) :
    (inPassage «king-saul» = true ∧
     inPassage «mikhal» = true ∧
     inPassage «king-david» = true ∧
     inPassage «palti-the-son-of-laish» = true ∧
     inPassage «adriel» = true ∧
     (words.drop 42).take 10 = ["ושאול", "נתן", "את", "מיכל", "בתו", "אשת", "דוד", "לפלטי", "בן", "ליש"]) ∧
    (r = «palti-the-son-of-laish» ∧ r ≠ «king-david» ∧ r ≠ «adriel») := by
  refine ⟨by decide, ?_⟩
  rw [h.2.2.2]
  decide

end Talmud.MichalTwoAttributions
