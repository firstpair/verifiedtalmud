import VerifiedTalmud.Catalog
/-! 21a:1. The flag says whether there are many soldiers. Many soldiers in Meḥoza. -/
namespace Talmud.SoldiersOfMehoza
open Catalog

def words : List String := ["משום", "דנפישי", "בני", "חילא", "דמחוזא"]

abbrev opened2794 (manySoldiers : Bool) : Bool := !manySoldiers

theorem textualCase  :
    ((words.drop 0).take 1 = ["משום"]) ∧
    (opened2794 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["דנפישי", "בני", "חילא", "דמחוזא"]) ∧
    (opened2794 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoldiersOfMehoza
