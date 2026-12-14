import VerifiedTalmud.Catalog
/-! 59b:1. The flags mark a gold jewel and the shape of Jerusalem. It is a gold ornament in the form of Jerusalem, like the one Rabbi Akiva made. He made it for his wife; a gold jewel of another shape is not this ornament. -/
namespace Talmud.JerusalemOfGoldForHisWife
open Catalog

def words : List String := ["כדעבד", "ליה", "רבי", "עקיבא", "לדביתהו"]

abbrev cityOfGold (goldJewel jerusalemShape : Bool) : Bool := goldJewel && jerusalemShape

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["כדעבד", "ליה", "רבי", "עקיבא"]) ∧
    (cityOfGold true true = true ∧ cityOfGold false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 1 = ["לדביתהו"]) ∧
    (cityOfGold g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.JerusalemOfGoldForHisWife
