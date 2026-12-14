import VerifiedTalmud.Catalog
/-! 42b:7–9. The first flag says the nest is of the consecrated tree’s wood, the second that the wood grew after the consecration. If the branches came from the tree itself they are consecrated, so misuse should apply. It speaks of growths that came after the consecration, and the tanna holds there is no misuse for such growths; Rabbi Abbahu then reports Rabbi Yoḥanan’s reading of “knock down” as the chicks. -/
namespace Talmud.NestFromAConsecratedTree
open Catalog

def paragraph7 : List String := ["אלא", "אי", "אמרת", "ששברה", "עצים", "ממנו", "וקינתה", "בהן", "אמאי", "לא", "מועלין", "הא", "קדישי"]
def paragraph8 : List String := ["מידי", "איריא", "הכא", "בגידולין", "הבאין", "לאחר", "מכאן", "עסקינן", "וקא", "סבר", "אין", "מעילה", "בגידולין"]
def paragraph9 : List String := ["ורבי", "אבהו", "א\"ר", "יוחנן", "מאי", "יתיז", "יתיז", "באפרוחין"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev meilah (consecratedWood laterGrowth : Bool) : Bool := consecratedWood && !laterGrowth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 26).take 2 = ["ורבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["יוחנן", "מאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["אמאי", "לא", "מועלין", "הא", "קדישי"]) ∧
    (meilah true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 5 = ["וקא", "סבר", "אין", "מעילה", "בגידולין"]) ∧
    (meilah c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NestFromAConsecratedTree
