import VerifiedTalmud.Catalog
/-! 48b:1. True denotes water and the western position respectively. The aim of synchronized flow is given without numerical rates. Allow the specified location and the explicit swapped case, holding the other requirements fixed. -/
namespace Talmud.SimultaneousFinishAndSwitchedBasins
open Catalog

def words : List String := ["כמין", "שני", "חוטמין", "דקין", "(ואחד)", "מעובה", "ואחד", "דק", "כדי", "שיהו", "שניהם", "כלין", "בבת", "אחת", "מערבו", "של", "מים", "מזרחו", "של", "יין", "עירה", "של", "מים", "לתוך", "של", "יין", "ושל", "יין", "לתוך", "של", "מים", "יצא"]

abbrev assigned (water west : Bool) := water == west
abbrev valid (water west : Bool) := assigned water west || assigned water (!west)

theorem textualCase  :
    ((words.drop 5).take 9 = ["מעובה", "ואחד", "דק", "כדי", "שיהו", "שניהם", "כלין", "בבת", "אחת"] ∧
     (words.drop 14).take 6 = ["מערבו", "של", "מים", "מזרחו", "של", "יין"]) ∧
    (assigned true true = true ∧ assigned false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 20).take 12 = ["עירה", "של", "מים", "לתוך", "של", "יין", "ושל", "יין", "לתוך", "של", "מים", "יצא"]) ∧
    (assigned w (!w) = false ∧ valid w (!w) = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SimultaneousFinishAndSwitchedBasins
