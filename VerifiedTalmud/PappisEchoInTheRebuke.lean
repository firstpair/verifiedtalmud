import VerifiedTalmud.Catalog
/-! 85a:15. Isolate the end of each clause without identifying the people addressed. Remove the initial preposition from the origin word and compare the next three letters. -/
namespace Talmud.PappisEchoInTheRebuke
open Catalog

def words : List String := ["אמר", "רב", "פפי", "משום", "דאתיתו", "ממולאי", "אמריתו", "מילי", "מוליתא"]

abbrev origin := words[5]!
abbrev speech := words[8]!

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 1).take 2 = ["רב", "פפי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappi» = true ∧
     (words.drop 3).take 3 = ["משום", "דאתיתו", "ממולאי"] ∧
     (words.drop 6).take 3 = ["אמריתו", "מילי", "מוליתא"]) ∧
    (origin = "ממולאי" ∧ speech = "מוליתא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappi» = true ∧
     (words.drop 5).take 1 = ["ממולאי"] ∧
     (words.drop 8).take 1 = ["מוליתא"]) ∧
    ((origin.toList.drop 1).take 3 = speech.toList.take 3 ∧ (origin.toList.drop 1).take 4 ≠ speech.toList.take 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappisEchoInTheRebuke
