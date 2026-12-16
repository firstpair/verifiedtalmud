import VerifiedTalmud.Catalog
/-! 103b:1. Ze’eiri limits the ruling to an independent minḥa before the reference to barley. The construct minḥat binds the word to its qualifier. Neither barley alone nor a meal offering expressed in construct form supplies the independent opening needed here. -/
namespace Talmud.TheIndependentWordForMealOffering
open Catalog

def words : List String := ["אמר", "זעירי", "לא", "שנו", "אלא", "דאמר", "מנחה", "אבל", "לא", "אמר", "מנחה", "לא"]

abbrev binds725 (mentionsMeal constructForm : Bool) := mentionsMeal && !constructForm

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 1).take 1 = ["זעירי"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «zeiri» = true ∧
     (words.drop 0).take 7 = ["אמר", "זעירי", "לא", "שנו", "אלא", "דאמר", "מנחה"]) ∧
    (binds725 m c = true ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «zeiri» = true ∧
     (words.drop 7).take 5 = ["אבל", "לא", "אמר", "מנחה", "לא"]) ∧
    (binds725 false c = binds725 true true ∧ binds725 false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheIndependentWordForMealOffering
