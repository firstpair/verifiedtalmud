import VerifiedTalmud.Catalog
/-! 3b:17–18. True means complete tipping is expected. Water flows readily and produce needs the basket tipped fully, so the two cases differ. Compare concern about leaving a residue with ease of flow. Treat these as alternative grounds for the same prediction. -/
namespace Talmud.WaterProduceAndTheRim
open Catalog

def paragraph17 : List String := ["לימא", "חזקיה", "לית", "ליה", "דר'", "ינאי", "מיא", "שרקי", "פירי", "לא", "שרקי"]
def paragraph18 : List String := ["אי", "נמי", "מיא", "לא", "קפיד", "עלייהו", "פירי", "קפיד", "עלייהו"]

def words : List String := paragraph17 ++ paragraph18
abbrev byFlow (slides : Bool) := !slides
abbrev byCare (particular : Bool) := particular

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חזקיה"]) else
  if p = «rabbi-yannai» then decide ((words.drop 4).take 2 = ["דר'", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 6 = ["לימא", "חזקיה", "לית", "ליה", "דר'", "ינאי"] ∧
     (words.drop 6).take 5 = ["מיא", "שרקי", "פירי", "לא", "שרקי"]) ∧
    (byFlow true = false ∧ byFlow false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s c : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 9 = ["אי", "נמי", "מיא", "לא", "קפיד", "עלייהו", "פירי", "קפיד", "עלייהו"]) ∧
    (byFlow s = byCare c ↔ s ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.WaterProduceAndTheRim
