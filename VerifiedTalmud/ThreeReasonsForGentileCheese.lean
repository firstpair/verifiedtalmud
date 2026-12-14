import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35b:2–3. Count the reasons of Rav Malkiya, Rav Ḥisda and Rav Naḥman bar Yitzḥak once each. Rav Adda bar Ahava, in whose name Rav Malkiya speaks, is not identified among his namesakes. The sap is forbidden because it counts as fruit. -/
namespace Talmud.ThreeReasonsForGentileCheese
open Catalog

def paragraph2 : List String := ["רב", "מלכיא", "משמיה", "דרב", "אדא", "בר", "אהבה", "אמר", "מפני", "שמחליקין", "פניה", "בשומן", "חזיר", "רב", "חסדא", "אמר", "מפני", "שמעמידין", "אותה", "בחומץ", "רב", "נחמן", "בר", "יצחק", "אמר", "מפני", "שמעמידין", "אותה", "בשרף", "הערלה"]
def paragraph3 : List String := ["כמאן", "כי", "האי", "תנא", "(דתניא)", "ר\"א", "אומר", "המעמיד", "בשרף", "הערלה", "אסור", "מפני", "שהוא", "פירי"]

def words : List String := paragraph2 ++ paragraph3
abbrev curdledForbidden (orlaSap sapIsFruit : Bool) := orlaSap && sapIsFruit

def inPassage (p : Person) : Bool :=
  if p = «rav-malkiya» then decide ((words.drop 0).take 2 = ["רב", "מלכיא"]) else
  if p = «rav-chisda» then decide ((words.drop 13).take 3 = ["רב", "חסדא", "אמר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 20).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (pigFat vinegar sap : Nat) :
    (inPassage «rav-malkiya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 5 = ["מפני", "שמחליקין", "פניה", "בשומן", "חזיר"] ∧
     (words.drop 16).take 4 = ["מפני", "שמעמידין", "אותה", "בחומץ"] ∧
     (words.drop 25).take 5 = ["מפני", "שמעמידין", "אותה", "בשרף", "הערלה"]) ∧
    (pigFat = 1 → vinegar = 1 → sap = 1 → pigFat + vinegar + sap = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rav-malkiya» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 37).take 7 = ["המעמיד", "בשרף", "הערלה", "אסור", "מפני", "שהוא", "פירי"]) ∧
    (curdledForbidden true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ThreeReasonsForGentileCheese
