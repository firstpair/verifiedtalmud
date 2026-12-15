import VerifiedTalmud.Catalog
/-! 24b:8–9. The flags mark a liquid from olives or grapes and eating the fruit itself. Lashes are given only for what comes out of olives and grapes, not for the juice of mulberries, figs or pomegranates; Rabbi Zeira reads this as excluding consumption not in the usual manner. The flags mark a case about the fruit itself and eating it abnormally. Abaye: the proof would hold only for the fruit itself eaten abnormally; the juice of other fruit is mere sweat, so the baraita proves nothing about abnormal eating. -/
namespace Talmud.OrlaJuiceAndAbnormalEating
open Catalog

def paragraph8 : List String := ["אמר", "ר'", "זירא", "אף", "אנן", "נמי", "תנינ'", "אין", "סופגין", "את", "הארבעים", "משום", "ערלה", "אלא", "על", "היוצא", "מן", "הזיתים", "ומן", "הענבים", "בלבד", "ואילו", "מתותים", "תאנים", "ורמונים", "לא", "מאי", "טעמא", "לאו", "משו'", "דלא", "קאכיל", "להו", "דרך", "הנאתן"]
def paragraph9 : List String := ["אמר", "ליה", "אביי", "בשלמא", "אי", "אשמעינן", "פרי", "גופא", "דלא", "קאכיל", "ליה", "דרך", "הנאתו", "שפיר", "אלא", "הכא", "משום", "דזיעה", "בעלמא", "הוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev lashesForJuice (oliveOrGrape fruitItself : Bool) : Bool := fruitItself || oliveOrGrape
abbrev proves (aboutFruitItself eatenAbnormally : Bool) : Bool := aboutFruitItself && eatenAbnormally

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["ר'", "זירא"]) else
  if p = «abaye» then decide ((words.drop 37).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 8 = ["אלא", "על", "היוצא", "מן", "הזיתים", "ומן", "הענבים", "בלבד"]) ∧
    (lashesForJuice true f = true ∧ lashesForJuice false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 51).take 4 = ["משום", "דזיעה", "בעלמא", "הוא"]) ∧
    (proves false a = false ∧ proves true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OrlaJuiceAndAbnormalEating
