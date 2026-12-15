import VerifiedTalmud.Catalog
/-! 14b:7. One for Rav and one for Shmuel: two. For Shmuel the dispute is only over boards narrower than four handbreadths; boards four wide are unfit for all. -/
namespace Talmud.BaraitotForRavAndForShmuel
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "תניא", "כוותיה", "דשמואל"]

abbrev supported (ravBaraita shmuelBaraita : Bool) : Nat := (if ravBaraita then 1 else 0) + (if shmuelBaraita then 1 else 0)
abbrev everyoneUnfit (shmuelView : Bool) (width : Nat) : Bool := shmuelView && decide (4 ≤ width)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["תניא", "כוותיה", "דרב"]) ∧
    (supported true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 3 = ["תניא", "כוותיה", "דשמואל"]) ∧
    (everyoneUnfit true 4 = true ∧ everyoneUnfit true 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BaraitotForRavAndForShmuel
