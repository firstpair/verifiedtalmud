import VerifiedTalmud.Catalog
/-! 22b:20. Both animals are unblemished and exactly one is offered. A true flag means the lost animal was found after the owner achieved atonement. -/
namespace Talmud.LostSinOfferingFound
open Catalog

def words : List String := ["המפריש", "חטאת", "ואבדה", "והפריש", "אחרת", "תחתיה", "לא", "הספיק", "להקריבה", "עד", "שנמצאת", "הראשונה", "היו", "שתיהן", "תמימות", "אחת", "מהן", "תיקרב", "חטאת", "והשניה", "תמות", "דברי", "רבי", "וחכמים", "אומרים", "אין", "חטאת", "מתה", "אלא", "שנמצאת", "מאחר", "שכיפרו", "הבעלים", "ואין", "המעות", "הולכים", "לים", "המלח", "אלא", "שנמצאו", "מאחר", "שכיפרו", "הבעלים"]

abbrev sagesDies (foundAfterAtonement : Bool) := foundAfterAtonement

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 21).take 2 = ["דברי", "רבי"]) else
  false

theorem textualCase (o d : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 15).take 6 = ["אחת", "מהן", "תיקרב", "חטאת", "והשניה", "תמות"]) ∧
    (o + d = 2 → o = 1 → d = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 25).take 8 = ["אין", "חטאת", "מתה", "אלא", "שנמצאת", "מאחר", "שכיפרו", "הבעלים"]) ∧
    (sagesDies f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LostSinOfferingFound
