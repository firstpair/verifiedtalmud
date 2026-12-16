import VerifiedTalmud.Catalog
/-! 128a:16. Consider only indirect contact through the living animal. The two readings differ exactly if the body is touched and the limb itself is susceptible. Even with contact and susceptibility fixed, the result depends on the unresolved status of the living animal as a handle. -/
namespace Talmud.RabbahsLivingAnimalHandleQuestion
open Catalog

def words : List String := ["בעי", "רבה", "בהמה", "בחייה", "מהו", "שתעשה", "יד", "לאבר", "תיקו"]

abbrev via165 (touch susceptible handle : Bool) := touch && susceptible && handle

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 8 = ["בעי", "רבה", "בהמה", "בחייה", "מהו", "שתעשה", "יד", "לאבר"]) ∧
    (via165 t s true ≠ via165 t s false ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 7 = ["בהמה", "בחייה", "מהו", "שתעשה", "יד", "לאבר", "תיקו"]) ∧
    (via165 true true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RabbahsLivingAnimalHandleQuestion
