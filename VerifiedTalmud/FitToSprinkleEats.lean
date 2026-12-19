import VerifiedTalmud.Catalog
/-! 99a:1–2. The flag says whether the priest is fit to sprinkle. Fitness to sprinkle suffices. -/
namespace Talmud.FitToSprinkleEats
open Catalog

def paragraph1 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "ר\"ל", "דאמר", "קרא", "(ויקרא", "ו,", "יט)", "הכהן", "המחטא", "אותה", "יאכלנה", "כהן", "המחטא", "יאכל", "שאינו", "מחטא", "אינו", "אוכל"]
def paragraph2 : List String := ["וכללא", "הוא", "והרי", "משמרה", "כולה", "דאין", "מחטאין", "ואוכלין", "ראוי", "לחיטוי", "קאמרינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev eats3522 (fitToSprinkle : Bool) : Bool := fitToSprinkle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 7 = ["כהן", "המחטא", "יאכל", "שאינו", "מחטא", "אינו", "אוכל"]) ∧
    (eats3522 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 30).take 3 = ["ראוי", "לחיטוי", "קאמרינן"]) ∧
    (eats3522 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FitToSprinkleEats
