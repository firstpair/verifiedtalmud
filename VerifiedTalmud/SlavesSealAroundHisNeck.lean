import VerifiedTalmud.Catalog
/-! 58a:7. The first flag marks a seal around the neck, the second a seal on his clothes. Shmuel permits the seal on the neck. A seal on the clothes is not permitted; whatever the first flag, a seal on the clothes makes it forbidden. -/
namespace Talmud.SlavesSealAroundHisNeck
open Catalog

def words : List String := ["גופא", "אמר", "שמואל", "יוצא", "העבד", "בחותם", "שבצוארו", "אבל", "לא", "בחותם", "שבכסותו", "תניא", "נמי", "הכי", "יוצא", "העבד", "בחותם", "שבצוארו", "אבל", "לא", "בחותם", "שבכסותו"]

abbrev mayGoOut (onNeck onClothes : Bool) : Bool := onNeck && !onClothes

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 4 = ["יוצא", "העבד", "בחותם", "שבצוארו"]) ∧
    (mayGoOut true false = true ∧ mayGoOut n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 4 = ["אבל", "לא", "בחותם", "שבכסותו"]) ∧
    (mayGoOut n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.SlavesSealAroundHisNeck
