import VerifiedTalmud.Catalog
/-! 67b:1. In Ulla’s argument, isolate the defect of theft. Assume acquisition on despair alone would cure it. Before despair both views exclude the offering, whereas afterward the position on transfer matters. Keeping other defects and any later transfer out of the model, disqualification at both times rules out acquisition by despair alone. -/
namespace Talmud.StolenOfferingAndDespair
open Catalog

def words : List String := ["אף", "גזול", "דלית", "ליה", "תקנתא", "לא", "שנא", "לפני", "יאוש", "ולא", "שנא", "אחר", "יאוש"]

def context67ap13 : List String := ["אמר", "עולא", "מניין", "ליאוש", "שאינו", "קונה", "שנאמר", "(מלאכי", "א,", "יג)", "והבאתם", "גזול", "את", "הפסח", "ואת", "החולה", "גזול", "דומיא", "דפסח", "מה", "פסח", "דלית", "ליה", "תקנתא", "כלל"]
def eligible (despair transfers : Bool) := despair && transfers
def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context67ap13.drop 0).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 0).take 5 = ["אף", "גזול", "דלית", "ליה", "תקנתא"]) ∧
    (((context67ap13.drop 16).take 9 = ["גזול", "דומיא", "דפסח", "מה", "פסח", "דלית", "ליה", "תקנתא", "כלל"]) ∧ (eligible false t = false ∧ eligible true t = t)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 5).take 8 = ["לא", "שנא", "לפני", "יאוש", "ולא", "שנא", "אחר", "יאוש"]) ∧
    (((context67ap13.drop 16).take 9 = ["גזול", "דומיא", "דפסח", "מה", "פסח", "דלית", "ליה", "תקנתא", "כלל"]) ∧ ((eligible false t = false ∧ eligible true t = false) ↔ t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.StolenOfferingAndDespair
