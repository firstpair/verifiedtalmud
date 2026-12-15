import VerifiedTalmud.Catalog
/-! 32b:14–15. The first flag marks a gentile’s animal, the second that preventing animal suffering is Torah law. “You shall refrain” and “you shall help” are written about unloading, so the baraita lets him refuse to unload, which fits only if suffering is not Torah law. The flags are as before. It is Rabbi Yosei HaGelili, who holds that animal suffering is not Torah law; on the other view he could not refuse. -/
namespace Talmud.YoseHaGeliliOnAnimalSuffering
open Catalog

def paragraph14 : List String := ["והא", "וחדלת", "ועזב", "תעזב", "בפריקה", "הוא", "דכתיבי"]
def paragraph15 : List String := ["א\"ל", "הא", "מני", "רבי", "יוסי", "הגלילי", "היא", "דאמר", "צער", "בעלי", "חיים", "לאו", "דאורייתא"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayRefuse (gentilesAnimal sufferingIsTorahLaw : Bool) : Bool := gentilesAnimal && !sufferingIsTorahLaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 10).take 4 = ["רבי", "יוסי", "הגלילי", "היא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 7 = ["והא", "וחדלת", "ועזב", "תעזב", "בפריקה", "הוא", "דכתיבי"]) ∧
    (mayRefuse g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 14).take 6 = ["דאמר", "צער", "בעלי", "חיים", "לאו", "דאורייתא"]) ∧
    (mayRefuse g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.YoseHaGeliliOnAnimalSuffering
