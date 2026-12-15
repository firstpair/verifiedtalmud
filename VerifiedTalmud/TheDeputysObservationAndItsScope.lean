import VerifiedTalmud.Catalog
/-! 104a:10–11. Hold the hide going out to burning as the observation and distinguish prescribed burning from burning due to disqualification. Use independent sightings for bulls and goats whose normal rite requires burning. -/
namespace Talmud.TheDeputysObservationAndItsScope
open Catalog

def paragraph10 : List String := ["א\"ר", "חנינא", "סגן", "הכהנים", "כו':", "ולא", "הרי", "פרים", "הנשרפים", "ושעירים", "הנשרפים"]
def paragraph11 : List String := ["למצותן", "לא", "קאמרינן"]

def words : List String := paragraph10 ++ paragraph11
abbrev counterexample (seen prescribed : Bool) := seen && !prescribed
abbrev unrestricted (seen : Bool) := seen

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 1).take 3 = ["חנינא", "סגן", "הכהנים"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 5).take 6 = ["ולא", "הרי", "פרים", "הנשרפים", "ושעירים", "הנשרפים"] ∧
     (words.drop 11).take 3 = ["למצותן", "לא", "קאמרינן"]) ∧
    (unrestricted s ≠ counterexample s p ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (bulls goats : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 11).take 3 = ["למצותן", "לא", "קאמרינן"]) ∧
    ((counterexample bulls true || counterexample goats true) = false) := by
  refine ⟨by decide, ?_⟩
  cases bulls <;> cases goats <;> decide

end Talmud.TheDeputysObservationAndItsScope
