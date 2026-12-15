import VerifiedTalmud.Catalog
/-! 58b:10. They form one connected unit. The model tests intactness only with respect to the clapper’s attachment. With the clapper removed, the inference of breakage depends on treating the pair as one. The aligned explanation presents this as an objection. -/
namespace Talmud.RavaOnTheBellAndItsClapper
open Catalog

def words : List String := ["מתיב", "רבא", "הזוג", "והעינבל", "חיבור"]

abbrev intact (connectedUnit attached : Bool) := !connectedUnit || attached

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["מתיב", "רבא", "הזוג", "והעינבל", "חיבור"]) ∧
    (intact true true = true ∧ intact true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["הזוג", "והעינבל", "חיבור"]) ∧
    (intact u false = false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RavaOnTheBellAndItsClapper
