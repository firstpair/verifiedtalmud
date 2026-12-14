import VerifiedTalmud.Catalog
/-! 171b:17. In the first version Ravina puts the question to Rav Ashi. In the second version Rav Ashi is the one who asks, so he takes part in both versions. His interlocutor there, Rav Kahana, is not modeled: the catalog has several Rav Kahana entries that cannot yet be told apart. -/
namespace Talmud.RavinaOrAshiAsksTheQuestion
open Catalog

def words : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "ואמרי", "לה", "רב", "אשי", "לרב", "כהנא"]

abbrev asker (firstVersion : Bool) : Person := if firstVersion then «ravina-(i)» else «rav-ashi»
abbrev addressee (firstVersion : Bool) : Option Person := if firstVersion then some «rav-ashi» else none

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 3).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["אמר", "ליה", "רבינא", "לרב", "אשי"]) ∧
    (asker true = «ravina-(i)» ∧ addressee true = some «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 5).take 6 = ["ואמרי", "לה", "רב", "אשי", "לרב", "כהנא"]) ∧
    (asker false = «rav-ashi» ∧ addressee true = some (asker false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinaOrAshiAsksTheQuestion
