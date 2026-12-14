import VerifiedTalmud.Catalog
/-! 113b:7–8. Count each bed and the blankets as one each. One bed is for eating and one for sleeping, as Shmuel warned against the dangers that follow eating without walking. -/
namespace Talmud.TwoBedsForTheDebtor
open Catalog

def paragraph7 : List String := ["אמר", "מר", "נותן", "מטה", "ומטה", "ומצע", "לעשיר", "מטה", "ומטה", "ומפץ", "לעני", "למאן", "אילימא", "לאשתו", "ולבניו", "ולבנותיו", "הא", "אמרת", "לו", "אבל", "לא", "לאשתו", "ולבניו", "ולבנותיו", "אלא", "אידי", "ואידי", "לדידיה"]
def paragraph8 : List String := ["תרתי", "למה", "לי", "חדא", "דאכיל", "עלה", "וחדא", "דזג", "עלה", "כדשמואל", "דאמר", "שמואל", "כל", "מילי", "ידענא", "אסותייהו", "לבר", "מהני", "תלת", "מאן", "דאכיל", "אהינא", "מרירא", "אליבא", "ריקנא", "ומאן", "דאסר", "מיתנא", "דכיתנא", "רטיבא", "אחרציה", "ומאן", "דאכיל", "נהמא", "ולא", "מסגי", "ארבעה", "גרמידי"]

def words : List String := paragraph7 ++ paragraph8
abbrev bedsNeeded (eatsOnOne sleepsOnOther : Bool) : Nat := (if eatsOnOne then 1 else 0) + (if sleepsOnOther then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 3 = ["כדשמואל", "דאמר", "שמואל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 5 = ["נותן", "מטה", "ומטה", "ומצע", "לעשיר"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 6 = ["חדא", "דאכיל", "עלה", "וחדא", "דזג", "עלה"]) ∧
    (bedsNeeded true true = 2 ∧ bedsNeeded true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBedsForTheDebtor
