import VerifiedTalmud.Catalog
/-! 107b:1. The wall and additional partition recur together. Negation of the surrounding enclosure distinguishes the second case. Model exposure to passersby under the reported concern about the evil eye. Visible means observable in the absence of screening. -/
namespace Talmud.TheEnclosedPlotNearTown
open Catalog

def words : List String := ["לא", "קשיא", "הא", "דמהדר", "ליה", "שורא", "ורתקא", "הא", "דלא", "מהדר", "ליה", "שורא", "ורתקא"]

abbrev wall144 := (words.drop 5).take 2
abbrev end144 := words.drop 11
abbrev neg144 := (words.drop 8).take 3
abbrev exposure144 (visible enclosure : Bool) := visible && !enclosure

theorem textualCase  :
    ((words.drop 2).take 5 = ["הא", "דמהדר", "ליה", "שורא", "ורתקא"] ∧
     (words.drop 7).take 6 = ["הא", "דלא", "מהדר", "ליה", "שורא", "ורתקא"]) ∧
    (wall144 = end144 ∧ neg144 = ["דלא","מהדר","ליה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    ((words.drop 0).take 2 = ["לא", "קשיא"] ∧
     (words.drop 7).take 6 = ["הא", "דלא", "מהדר", "ליה", "שורא", "ורתקא"]) ∧
    (exposure144 v false ≠ exposure144 v true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheEnclosedPlotNearTown
