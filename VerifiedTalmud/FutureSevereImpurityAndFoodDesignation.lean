import VerifiedTalmud.Catalog
/-! 121b:1. The baraita beginning at the end of 121a identifies Rabbi Yose. For the kosher bird carcass, eventual severe impurity waives preparation by liquid while retaining designation as food. Compare the case with the ordinary liquid requirement, keeping food designation fixed. This tests susceptibility alone. -/
namespace Talmud.FutureSevereImpurityAndFoodDesignation
open Catalog

def words : List String := ["שסופה", "לטמא", "טומאה", "חמורה"]

abbrev susceptible1565 (food liquid severe : Bool) := food && (liquid || severe)
def inPassage (p : Person) : Bool := [«rabbi-yose-b-chalafta»].contains p

theorem textualCase (f l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["שסופה", "לטמא", "טומאה", "חמורה"]) ∧
    (susceptible1565 f l true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (f l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 4 = ["שסופה", "לטמא", "טומאה", "חמורה"]) ∧
    (susceptible1565 f l true ≠ susceptible1565 f l false ↔ f = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.FutureSevereImpurityAndFoodDesignation
