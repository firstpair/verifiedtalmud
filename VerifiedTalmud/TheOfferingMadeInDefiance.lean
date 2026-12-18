import VerifiedTalmud.Catalog
import VerifiedTalmud.OrdinaryAndUnusual
/-! 61a:11. The reply assigns the verse discussed by Rabbi Eliezer at 61a:9 to an offering made in defiance. Compare that additional case with ordinary worship alone. Hold the ordinary case fixed. This compares two readings of the clause and leaves other grounds outside the model. -/
namespace Talmud.TheOfferingMadeInDefiance
open Catalog

def words : List String := ["התם", "בזובח", "להכעיס"]

abbrev applies1713 (usual offering defiant : Bool) := usual || (offering && defiant)
def inPassage (p : Person) : Bool := [«rabbi-eliezer-b-hyrcanus»].contains p

theorem textualCase (u o d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 3 = ["התם", "בזובח", "להכעיס"]) ∧
    (applies1713 u o d ≠ u ↔ u = false ∧ o = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases o <;> cases d <;> decide

theorem consequence (u o d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 2 = ["בזובח", "להכעיס"]) ∧
    ((Talmud.OrdinaryAndUnusual.narrow «rabbi-eliezer-b-hyrcanus» (u = true) (o = true) ∧ applies1713 u o d = false) ↔ u = false ∧ o = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  unfold Talmud.OrdinaryAndUnusual.narrow; cases u <;> cases o <;> cases d <;> decide

end Talmud.TheOfferingMadeInDefiance
