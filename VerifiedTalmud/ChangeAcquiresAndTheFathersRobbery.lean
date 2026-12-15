import VerifiedTalmud.Catalog
/-! 67a:9–10. Rabbi Yonatan (the Amora cited by Rav Ḥisda) derives that change acquires: if the item is as he stole it, he returns it; if not, he pays its value. The flag marks a change, the number the value. It excludes his father’s robbery: an heir adds no fifth for it. With value 10, his own robbery adds 2 and his father’s nothing. -/
namespace Talmud.ChangeAcquiresAndTheFathersRobbery
open Catalog

def paragraph9 : List String := ["אמר", "רב", "חסדא", "א\"ר", "יונתן", "מניין", "לשנוי", "שהוא", "קונה", "שנאמר", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזלה", "מה", "ת\"ל", "אשר", "גזל", "אם", "כעין", "שגזל", "יחזיר", "ואם", "לאו", "דמים", "בעלמא", "בעי", "שלומי"]
def paragraph10 : List String := ["האי", "אשר", "גזל", "מיבעי", "למעוטי", "גזל", "אביו", "שאינו", "מוסיף", "חומש", "על", "גזל", "אביו"]

def words : List String := paragraph9 ++ paragraph10
abbrev owes (changed : Bool) (value : Nat) : Nat := if changed then value else 0
abbrev addsFifth (ownRobbery : Bool) (value : Nat) : Nat := if ownRobbery then value / 5 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 3).take 2 = ["א\"ר", "יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 24).take 6 = ["ואם", "לאו", "דמים", "בעלמא", "בעי", "שלומי"]) ∧
    (owes true 5 = 5 ∧ owes false 5 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 37).take 6 = ["שאינו", "מוסיף", "חומש", "על", "גזל", "אביו"]) ∧
    (addsFifth false 10 = 0 ∧ addsFifth true 10 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChangeAcquiresAndTheFathersRobbery
