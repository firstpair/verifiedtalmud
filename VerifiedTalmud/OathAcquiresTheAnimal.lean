import VerifiedTalmud.Catalog
/-! 106a:2. The oath acquires it, not the denial alone. Flags: an oath; the animal stands in a marsh, within his reach. There too the animal stands in a marsh, so the oath acquires it. -/
namespace Talmud.OathAcquiresTheAnimal
open Catalog

def words : List String := ["והאמר", "אילפא", "שבועה", "קונה", "שבועה", "היא", "דקניא", "אבל", "כפירה", "לא", "קניא", "הכא", "נמי", "דקיימא", "באגם"]

abbrev acquires (oath standsInMarsh : Bool) := oath && standsInMarsh

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 0).take 2 = ["והאמר", "אילפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «ilfa» = true ∧
     (words.drop 4).take 7 = ["שבועה", "היא", "דקניא", "אבל", "כפירה", "לא", "קניא"]) ∧
    (acquires false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «ilfa» = true ∧
     (words.drop 11).take 4 = ["הכא", "נמי", "דקיימא", "באגם"]) ∧
    (acquires true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OathAcquiresTheAnimal
