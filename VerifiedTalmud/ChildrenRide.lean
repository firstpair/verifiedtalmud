import VerifiedTalmud.Catalog
/-! 3b:1. The flag says whether it is for his children. Yes. -/
namespace Talmud.ChildrenRide
open Catalog

def words : List String := ["משום", "בניו", "אורחא", "הוא"]

abbrev usual3104 (forChildren : Bool) : Bool := forChildren

theorem textualCase  :
    ((words.drop 0).take 2 = ["משום", "בניו"]) ∧
    (usual3104 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["אורחא", "הוא"]) ∧
    (usual3104 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChildrenRide
