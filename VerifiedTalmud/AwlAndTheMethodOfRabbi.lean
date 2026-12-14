import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51a:14. The flags mark that Rabbi expounds by amplification and restriction and that he expounds by generalization and detail. Ravina (taken as Ravina I, Ameimar’s contemporary) finds the two together difficult. The flags mark generalization and detail, and amplification and restriction. At the awl Rabbi uses generalization and detail. -/
namespace Talmud.AwlAndTheMethodOfRabbi
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "למרימר", "ורבי", "ריבויי", "ומיעוטי", "דריש", "והא", "רבי", "כללי", "ופרטי", "דריש", "במרצע"]

abbrev conflict (usesAmplification usesGeneralization : Bool) : Bool := usesAmplification && usesGeneralization
abbrev methodAtAwl (generalization amplification : Bool) : Bool := generalization && !amplification

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רבינא", "למרימר"]) else
  if p = «mareimar» then decide ((words.drop 2).take 3 = ["רבינא", "למרימר", "ורבי"]) else
  if p = «rabi» then decide ((words.drop 4).take 3 = ["ורבי", "ריבויי", "ומיעוטי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 4 = ["ורבי", "ריבויי", "ומיעוטי", "דריש"]) ∧
    (conflict true true = true ∧ conflict a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (g : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 4 = ["כללי", "ופרטי", "דריש", "במרצע"]) ∧
    (methodAtAwl true false = true ∧ methodAtAwl g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AwlAndTheMethodOfRabbi
