import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 39b:15–16. The school of Rabbi Sheila permits it and a baraita forbids it. Made with oil and salt it is permitted; with water and salt it is forbidden. He forbids lining a pot with roasted flour because it may not be fully roasted. -/
namespace Talmud.VatikaAndRoastedFlour
open Catalog

def paragraph15 : List String := ["אמרי", "דבי", "ר'", "שילא", "ותיקא", "שרי", "והתניא", "ותיקא", "אסור", "לא", "קשיא", "הא", "דעבדיה", "במישחא", "ומילחא", "הא", "דעבדיה", "במיא", "ומילחא"]
def paragraph16 : List String := ["אמר", "מר", "זוטרא", "לא", "לימחי", "איניש", "קדרא", "בקמחא", "דאבישנא", "דילמא", "לא", "בשיל", "שפיר", "ואתי", "לידי", "חימוץ", "אמר", "רב", "יוסף", "לא", "ליחלוט", "איניש"]

def words : List String := paragraph15 ++ paragraph16
abbrev vatikaPermitted (withOil withWater : Bool) := withOil && !withWater
abbrev mayLeaven (flourAdded wellRoasted : Bool) := flourAdded && !wellRoasted

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 19).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 35).take 3 = ["אמר", "רב", "יוסף"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((paragraph15.drop 1).take 3 = ["דבי", "ר'", "שילא"]) else
  false

theorem textualCase (w : Bool) :
    (participant «rabbi-sheila» = true) ∧
    ((inPassage «mar-zutra» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 8 = ["הא", "דעבדיה", "במישחא", "ומילחא", "הא", "דעבדיה", "במיא", "ומילחא"]) ∧
    (vatikaPermitted true w = true ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (participant «rabbi-sheila» = true) ∧
    ((inPassage «mar-zutra» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 7 = ["דילמא", "לא", "בשיל", "שפיר", "ואתי", "לידי", "חימוץ"]) ∧
    (mayLeaven true r = false ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.VatikaAndRoastedFlour
