import VerifiedTalmud.Catalog
/-! 106a:14. Rav Huna asks Rav. The alternatives on 106b classify the vessels as needs of the altar or of the offerings. Rav first answers that the vessels come from the chamber collection. The objection concerning surplus funds follows separately. -/
namespace Talmud.FundingTheServiceVessels
open Catalog

def words : List String := ["בעא", "מיניה", "רב", "הונא", "מרב"]

abbrev fund200 (altar : Bool) := if altar then "maintenance" else "chamber"

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["מרב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["בעא", "מיניה", "רב", "הונא", "מרב"]) ∧
    (fund200 a = "maintenance" ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["בעא", "מיניה", "רב", "הונא", "מרב"]) ∧
    (fund200 false = "chamber" ∧ fund200 false ≠ fund200 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FundingTheServiceVessels
