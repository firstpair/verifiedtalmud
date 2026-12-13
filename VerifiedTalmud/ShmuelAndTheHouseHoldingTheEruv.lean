import VerifiedTalmud.Catalog
/-! 49a:17–18. Treat residence in the house holding the common eruv as a sufficient ground in the reply. Compare this with an explanation that requires a local loaf. Require an undivided deposit as a separate condition. Holding residence fixed as the host, the presence of a personal loaf cannot cure a split deposit. -/
namespace Talmud.ShmuelAndTheHouseHoldingTheEruv
open Catalog

def paragraph17 : List String := ["אמר", "ליה", "ר'", "אבא", "לרב", "יהודה", "בבי", "מעצרתא", "דבי", "רב", "זכאי", "מי", "אמר", "שמואל", "החולק", "את", "עירובו", "אינו", "עירוב", "והאמר", "שמואל", "בית", "שמניחין", "בו", "עירוב", "אינו", "צריך", "ליתן", "את", "הפת", "מ\"ט", "לאו", "משום", "דאמר", "דכיון", "דמנח", "בסלא", "כמאן", "דמנח", "הכא", "דמי", "ה\"נ", "כיון", "דמנח", "בסלא", "כמאן", "דמנח", "הכא", "דמי"]
def paragraph18 : List String := ["א\"ל", "התם", "אע\"פ", "שאין", "פת", "מ\"ט", "דכולהו", "הכא", "דיירי"]

def words : List String := paragraph17 ++ paragraph18
def included (house ownLoaf : Bool) := house || ownLoaf

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «rabbi-abba» then decide ((words.drop 3).take 2 = ["אבא", "לרב"]) else
  false

theorem textualCase (h l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 21).take 9 = ["בית", "שמניחין", "בו", "עירוב", "אינו", "צריך", "ליתן", "את", "הפת"] ∧
     (words.drop 51).take 3 = ["אע\"פ", "שאין", "פת"] ∧
     (words.drop 55).take 3 = ["דכולהו", "הכא", "דיירי"]) ∧
    (included h l ≠ l ↔ h = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (split l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 14).take 5 = ["החולק", "את", "עירובו", "אינו", "עירוב"] ∧
     (words.drop 55).take 3 = ["דכולהו", "הכא", "דיירי"]) ∧
    (((!split && included true l) = false) ↔ split = true) := by
  refine ⟨by decide, ?_⟩
  cases split <;> cases l <;> decide

end Talmud.ShmuelAndTheHouseHoldingTheEruv
