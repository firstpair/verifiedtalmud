import VerifiedTalmud.Catalog
/-! 5b:5–6. The first flag marks an animal fit for consecration, the second Rav’s teaching. One might think he means to buy and offer the animal itself and not to pay its value; Rav teaches otherwise. The first flag marks one who said “it is incumbent upon me”, the second one who said “this animal”. Only with “upon me” must he pay its assessment. -/
namespace Talmud.HeSaidUponMeNotThisAnimal
open Catalog

def paragraph5 : List String := ["אבל", "בהמה", "דבת", "מיקדש", "היא", "איכא", "למימר", "דהכי", "קאמר", "אי", "אמינא", "לה", "למרה", "מזבין", "לה", "ניהלי", "תיקדוש", "לה", "מהשתא", "ואקרבה", "אבל", "דמי", "לא", "קאמר", "קמ\"ל"]
def paragraph6 : List String := ["אמר", "רב", "אשי", "והוא", "דאמר", "עלי", "אבל", "אמר", "הרי", "זו", "לא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev intendsAnimalItself (consecratable ravTeaches : Bool) : Bool := consecratable && !ravTeaches
abbrev mustPayValue (saysUponMe saysThis : Bool) : Bool := saysUponMe && !saysThis

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 26).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 16).take 4 = ["תיקדוש", "לה", "מהשתא", "ואקרבה"]) ∧
    (intendsAnimalItself true r = !r ∧ intendsAnimalItself false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 28).take 7 = ["והוא", "דאמר", "עלי", "אבל", "אמר", "הרי", "זו"]) ∧
    (mustPayValue true false = true ∧ mustPayValue s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HeSaidUponMeNotThisAnimal
