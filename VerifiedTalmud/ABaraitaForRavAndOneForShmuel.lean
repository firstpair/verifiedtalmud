import VerifiedTalmud.Catalog
/-! 50b:5. One baraita is taught in accordance with Rav. Another baraita is taught in accordance with Shmuel, so each side has one, two in all. -/
namespace Talmud.ABaraitaForRavAndOneForShmuel
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "תניא", "כוותיה", "דשמואל"]

abbrev supportCount (forRav forShmuel : Bool) : Nat := (if forRav then 1 else 0) + (if forShmuel then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["דרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["תניא", "כוותיה", "דרב"]) ∧
    (supportCount true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 3 = ["תניא", "כוותיה", "דשמואל"]) ∧
    (supportCount true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ABaraitaForRavAndOneForShmuel
