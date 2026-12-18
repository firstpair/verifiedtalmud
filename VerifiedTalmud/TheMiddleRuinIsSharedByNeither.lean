import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoHousesAndThreeRuins
/-! 85b:1. Complete the report of Rav Naḥman through Rabba bar Avuh in Rav’s name at 85a:8. Index the three ruins from zero in order from the left house. Apply the adjacent-use rule. Restrict the comparison to the three ruins in the first arrangement and use by throwing. The two outer ruins each have a permitted user. -/
namespace Talmud.TheMiddleRuinIsSharedByNeither
open Catalog

def words : List String := ["והאמצעי", "אסור"]

abbrev use1652 (right : Bool) (n : Nat) := Talmud.TwoHousesAndThreeRuins.usable (decide (n = if right then 2 else 0)) true
def inPassage (p : Person) : Bool := [«rav-nachman-b-yaakov»,«rabbah-b-avuha»,«rav»].contains p

theorem textualCase (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["והאמצעי", "אסור"]) ∧
    (use1652 r 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["והאמצעי", "אסור"]) ∧
    (n < Talmud.TwoHousesAndThreeRuins.ruins → (use1652 true n = false ∧ use1652 false n = false ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [use1652,Talmud.TwoHousesAndThreeRuins.usable,Talmud.TwoHousesAndThreeRuins.ruins]
  omega

end Talmud.TheMiddleRuinIsSharedByNeither
