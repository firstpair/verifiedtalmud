import VerifiedTalmud.Catalog
/-! 7b:1. The first flag says the person is poor, the second that he gives charity. Mar Zutra includes even a poor man who lives on charity, so for him too the outcome turns on whether he gives. One who gives is shown no more signs of poverty, whatever his means. -/
namespace Talmud.CharityFromThePoorAndSignsOfPoverty
open Catalog

def words : List String := ["(נחום", "א,", "יב)", "ועניתיך", "אמר", "מר", "זוטרא", "אפי'", "עני", "המתפרנס", "מן", "הצדקה", "יעשה", "צדקה", "לא", "אענך", "עוד", "תני", "רב", "יוסף", "שוב", "אין", "מראין", "לו", "סימני", "עניות:"]

abbrev showsPoverty (poor gives : Bool) : Bool := poor && !gives

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 4).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 17).take 3 = ["תני", "רב", "יוסף"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 8).take 6 = ["עני", "המתפרנס", "מן", "הצדקה", "יעשה", "צדקה"]) ∧
    (showsPoverty true g = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (p : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 20).take 5 = ["שוב", "אין", "מראין", "לו", "סימני"]) ∧
    (showsPoverty p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CharityFromThePoorAndSignsOfPoverty
