import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 56a:5. Ze’eiri gives the fineness of the teeth as the reason; in the model fineness is necessary for the rule. Fine teeth alone would still let matter escape through the hole, so the answer adds crookedness: with fine teeth, inspection fails exactly when they are also crooked. -/
namespace Talmud.WeaselTeethFineAndCrooked
open Catalog

def words : List String := ["אמר", "זעירי", "אין", "בדיקה", "לחולדה", "מפני", "ששיניה", "דקות", "וכי", "שיניה", "דקות", "מאי", "הוי", "אמר", "רב", "אושעיא", "מפני", "ששיניה", "דקות", "ועקומות"]

abbrev noInspection (teethFine teethCrooked : Bool) := teethFine && teethCrooked

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 0).take 2 = ["אמר", "זעירי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 14).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase (t c : Bool) :
    (participant «rav-hoshaya» = true) ∧
    ((inPassage «zeiri» = true ∧
     (words.drop 0).take 8 = ["אמר", "זעירי", "אין", "בדיקה", "לחולדה", "מפני", "ששיניה", "דקות"]) ∧
    (noInspection t c = true → t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (c : Bool) :
    (participant «rav-hoshaya» = true) ∧
    ((inPassage «zeiri» = true ∧
     (words.drop 16).take 4 = ["מפני", "ששיניה", "דקות", "ועקומות"]) ∧
    (noInspection true c = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WeaselTeethFineAndCrooked
