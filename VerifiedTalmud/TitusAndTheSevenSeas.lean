import VerifiedTalmud.Catalog
import VerifiedTalmud.BronzeMouthIronClaws
/-! 57a:1. The conversation between Onkelos and Titus continues from 56b:18. Compare the last two words with the earlier order in 56b:17. The answer to Onkelos places judgment of Titus between gathering and burning in the daily sequence. Read the four verbs in narrative order. -/
namespace Talmud.TitusAndTheSevenSeas
open Catalog

def words : List String := ["במאי", "דפסיק", "אנפשיה", "כל", "יומא", "מכנשי", "ליה", "לקיטמיה", "ודייני", "ליה", "וקלו", "ליה", "ומבדרו", "אשב", "ימי"]

abbrev earlier1657 := Talmud.BronzeMouthIronClaws.words
def inPassage (p : Person) : Bool := [«titus»,«onkelos»].contains p

theorem textualCase  :
    (inPassage «titus» = true ∧
     inPassage «onkelos» = true ∧
     (words.drop 0).take 3 = ["במאי", "דפסיק", "אנפשיה"] ∧
     (words.drop 12).take 3 = ["ומבדרו", "אשב", "ימי"]) ∧
    ((earlier1657.drop 20).take 2 = words.drop 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «titus» = true ∧
     inPassage «onkelos» = true ∧
     (words.drop 3).take 10 = ["כל", "יומא", "מכנשי", "ליה", "לקיטמיה", "ודייני", "ליה", "וקלו", "ליה", "ומבדרו"]) ∧
    (([5,8,10,12] : List Nat).map (fun i => words[i]?) = [some "מכנשי",some "ודייני",some "וקלו",some "ומבדרו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TitusAndTheSevenSeas
