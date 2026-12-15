import VerifiedTalmud.Catalog
/-! 20a:21. The first flag says the crocus is in its clumps, the second that it is moist, as the baraita requires. Rabbi Abbahu compared only with crocus in its clumps. Rabbi Abbahu compared blood only with moist crocus in clumps, not with a single flower. -/
namespace Talmud.CrocusInItsClumps
open Catalog

def words : List String := ["כי", "אתו", "לקמיה", "דרבי", "אבהו", "אמר", "להו", "בגושייהו", "שנינו"]

abbrev validComparison (inClump moist : Bool) : Bool := inClump && moist

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 3).take 2 = ["דרבי", "אבהו"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 7).take 2 = ["בגושייהו", "שנינו"]) ∧
    (validComparison c m = true ↔ c = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 0).take 5 = ["כי", "אתו", "לקמיה", "דרבי", "אבהו"]) ∧
    (validComparison true true = true ∧ validComparison false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrocusInItsClumps
