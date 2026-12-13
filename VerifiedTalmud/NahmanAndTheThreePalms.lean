import VerifiedTalmud.Catalog
/-! 58b:15. The Exilarch values three palms at one hundred zuz. If each receives an equal share and the residual thirds in each share are fewer than three, exactly thirty-three zuz and one third is forced. This is the valuation challenged before Rav Naḥman. Rav Naḥman calls for appraisal on the larger scale of sixty. Express the before and after prices for that comparison in thirds of a zuz. The loss matches the Exilarch’s award exactly when the before price exceeds the after price by one hundred such units. -/
namespace Talmud.NahmanAndTheThreePalms
open Catalog

def words : List String := ["ההוא", "גברא", "דקץ", "קשבא", "מחבריה", "אתא", "לקמיה", "דריש", "גלותא", "א\"ל", "לדידי", "חזי", "לי", "ותלתא", "תאלתא", "בקינא", "הוו", "קיימי", "והוו", "שוו", "מאה", "זוזי", "זיל", "הב", "ליה", "תלתין", "ותלתא", "ותילתא", "אמר", "גבי", "ריש", "גלותא", "דדאין", "דינא", "דפרסאה", "למה", "לי", "אתא", "לקמיה", "דר\"נ", "א\"ל", "בששים"]

def thirdUnits (whole thirds : Nat) := 3*whole + thirds

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 39).take 1 = ["דר\"נ"]) else
  false

theorem textualCase (z f : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 5 = ["ותלתא", "תאלתא", "בקינא", "הוו", "קיימי"] ∧
     (words.drop 18).take 4 = ["והוו", "שוו", "מאה", "זוזי"] ∧
     (words.drop 25).take 3 = ["תלתין", "ותלתא", "ותילתא"]) ∧
    (f < 3 → (3 * thirdUnits z f = 300 ↔ z = 33 ∧ f = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold thirdUnits
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 6 = ["זיל", "הב", "ליה", "תלתין", "ותלתא", "ותילתא"] ∧
     (words.drop 37).take 5 = ["אתא", "לקמיה", "דר\"נ", "א\"ל", "בששים"]) ∧
    (a-b = thirdUnits 33 1 ↔ a = b+100) := by
  refine ⟨by decide, ?_⟩
  unfold thirdUnits
  omega

end Talmud.NahmanAndTheThreePalms
