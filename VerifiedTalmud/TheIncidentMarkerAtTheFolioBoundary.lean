import VerifiedTalmud.Catalog
/-! 15a:12. The sole word on this side of the boundary introduces a narrative. The marker exhausts this paragraph. The names and actions begin on 15b and are left for that continuation. -/
namespace Talmud.TheIncidentMarkerAtTheFolioBoundary
open Catalog

def words : List String := ["מעשה"]

abbrev opening486 := words.take 1
abbrev detail486 := words.drop 1

theorem textualCase  :
    ((words.drop 0).take 1 = ["מעשה"]) ∧
    (opening486.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["מעשה"]) ∧
    (detail486 = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheIncidentMarkerAtTheFolioBoundary
