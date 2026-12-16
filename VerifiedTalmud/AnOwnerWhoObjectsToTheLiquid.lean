import VerifiedTalmud.Catalog
/-! 63a:1. The attribution to Rabbi Yoḥanan begins on 62b. In the disputed case the owner’s objection determines whether the garment is impure. Reish Lakish regards the ability to emerge as sufficient. Compare the two tests with that physical condition held fixed. -/
namespace Talmud.AnOwnerWhoObjectsToTheLiquid
open Catalog

def words : List String := ["אם", "הקפיד", "עליו", "אין", "אי", "לא", "לא"]

abbrev objection765 (canEmerge objects : Bool) := canEmerge && objects

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 7 = ["אם", "הקפיד", "עליו", "אין", "אי", "לא", "לא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["אם", "הקפיד", "עליו", "אין", "אי", "לא", "לא"]) ∧
    (objection765 true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (e o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 3 = ["אי", "לא", "לא"]) ∧
    (objection765 e o ≠ e ↔ e = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

end Talmud.AnOwnerWhoObjectsToTheLiquid
