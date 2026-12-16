import VerifiedTalmud.Catalog
/-! 85b:9. The gatehouse, portico and balcony all fail the residential test for this courtyard eiruv. Use the same residential distinction to model the second ruling. For these locations the contribution flag cannot change the outcome. -/
namespace Talmud.ThreeSitesOutsideCourtyardResidence
open Catalog

def words : List String := ["מתני׳", "הנותן", "את", "עירובו", "בבית", "שער", "אכסדרה", "ומרפסת", "אינו", "עירוב", "והדר", "שם", "אינו", "אוסר", "עליו"]

inductive Site168 where | gatehouse | portico | balcony deriving DecidableEq
abbrev dwelling168 (s : Site168) := match s with
  | .gatehouse | .portico | .balcony => false
abbrev blocks168 (s : Site168) (joined : Bool) := dwelling168 s && !joined

theorem textualCase  :
    ((words.drop 1).take 9 = ["הנותן", "את", "עירובו", "בבית", "שער", "אכסדרה", "ומרפסת", "אינו", "עירוב"]) ∧
    (¬ ∃ s, dwelling168 s = true) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨s,h⟩
  cases s <;> cases h

theorem consequence (s : Site168) :
    ((words.drop 10).take 5 = ["והדר", "שם", "אינו", "אוסר", "עליו"]) ∧
    (blocks168 s false = false ∧ blocks168 s true = blocks168 s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeSitesOutsideCourtyardResidence
