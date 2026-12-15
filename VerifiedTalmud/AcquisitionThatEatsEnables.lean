import VerifiedTalmud.Catalog
/-! 66a:12–13. The first flag marks a rule about acquisitions, the second that the acquirer himself eats teruma. Ravina says the principle speaks of acquisitions: an acquisition who eats enables his own acquisitions to eat; one who does not eat does not. Plain Ravina is entered as ravina-(i), the catalog’s main entry. By Torah law they eat; the Rabbis decreed against it. -/
namespace Talmud.AcquisitionThatEatsEnables
open Catalog

def paragraph12 : List String := ["אמר", "רבינא", "קנין", "אוכל", "קאמר", "קנין", "אוכל", "מאכיל", "שאינו", "אוכל", "אינו", "מאכיל"]
def paragraph13 : List String := ["ורבא", "אמר", "מדאורייתא", "מיכל", "אכלי", "ורבנן", "הוא", "דגזרי", "בהו", "כדי", "שתאמר", "אני", "איני", "אוכלת", "עבדי", "אינן", "אוכלין", "זונה", "היא", "אצלו", "הלכך", "אתי", "לאפוקה"]

def words : List String := paragraph12 ++ paragraph13
abbrev enablesOthers (isAcquisition acquirerEats : Bool) : Bool := !isAcquisition || acquirerEats
abbrev slavesEat (byTorahLaw rabbinicDecree : Bool) : Bool := byTorahLaw && !rabbinicDecree

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rava» then decide ((words.drop 12).take 2 = ["ורבא", "אמר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 7 = ["קנין", "אוכל", "מאכיל", "שאינו", "אוכל", "אינו", "מאכיל"]) ∧
    (enablesOthers true e = e ∧ enablesOthers false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 7 = ["מדאורייתא", "מיכל", "אכלי", "ורבנן", "הוא", "דגזרי", "בהו"]) ∧
    (slavesEat true true = false ∧ slavesEat true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcquisitionThatEatsEnables
