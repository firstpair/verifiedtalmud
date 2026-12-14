import VerifiedTalmud.Catalog
/-! 9a:1–2. The saying reads the doubled verb as a promise of wealth; only the tenth itself is computed here. He tells him to go and try it. The flags record the invitation and the trial. -/
namespace Talmud.TitheToGrowRich
open Catalog

def paragraph1 : List String := ["(דברים", "יד,", "כב)", "עשר", "תעשר", "עשר", "בשביל", "שתתעשר"]
def paragraph2 : List String := ["אשכחיה", "ר'", "יוחנן", "לינוקא", "דריש", "לקיש", "אמר", "ליה", "אימא", "לי", "פסוקיך", "א\"ל", "עשר", "תעשר", "א\"ל", "ומאי", "עשר", "תעשר", "א\"ל", "עשר", "בשביל", "שתתעשר", "אמר", "ליה", "מנא", "לך", "א\"ל", "זיל", "נסי"]

def words : List String := paragraph1 ++ paragraph2
abbrev tithe (n : Nat) := n / 10
abbrev tested (invited tried : Bool) := invited && tried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["יוחנן", "לינוקא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["דריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 5 = ["עשר", "תעשר", "עשר", "בשביל", "שתתעשר"]) ∧
    (tithe 100 = 10 ∧ 100 - tithe 100 = 90) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 35).take 2 = ["זיל", "נסי"]) ∧
    (tested true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TitheToGrowRich
