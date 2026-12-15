import VerifiedTalmud.Catalog
/-! 13a:19–21. First flag: the child certainly nursed the measure; second: it certainly nursed it within the time of eating half a loaf. Rava rests the ruling on this double doubt; only when both are certain is the child impure. First flag: the breast counts as a spring, so its milk needs no preparation; second: the drop was soiled on the nipple. Rabbi Yoḥanan explains the mishna by the soiled drop, which shows that the milk is not treated as coming from a spring. -/
namespace Talmud.NursingChildAndTheDrippingMilk
open Catalog

def paragraph19 : List String := ["אלא", "אמר", "רבא", "היינו", "טעמא", "דבנה", "טהור", "דספק", "ינק", "כשיעור", "וספק", "לא", "ינק", "ואם", "תמצא", "לומר", "ינק", "ספק", "ינקו", "באכילת", "פרס", "ספק", "ינקו", "ביותר", "מכדי", "אכילת", "פרס"]
def paragraph20 : List String := ["ולרבא", "מקום", "חלב", "מעיין", "הוא", "ולא", "צריך", "הכשר"]
def paragraph21 : List String := ["והתנן", "האשה", "שנטף", "חלב", "מדדיה", "ונפל", "לאויר", "תנור", "תנור", "טמא", "וקשיא", "לן", "במאי", "איתכשר", "ואמר", "רבי", "יוחנן", "בטיפה", "מלוכלכת", "ע\"פ", "הדד"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev childPure (certainMeasure certainTime : Bool) : Bool := !(certainMeasure && certainTime)
abbrev susceptible (springSource soiledDrop : Bool) : Bool := springSource || soiledDrop

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 3 = ["ואמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (m t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["ינק", "כשיעור", "וספק", "לא", "ינק"]) ∧
    (childPure false t = true ∧ childPure m false = true ∧ childPure true true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 49).take 5 = ["ואמר", "רבי", "יוחנן", "בטיפה", "מלוכלכת"]) ∧
    (susceptible false true = true ∧ susceptible false false = false ∧ susceptible true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NursingChildAndTheDrippingMilk
