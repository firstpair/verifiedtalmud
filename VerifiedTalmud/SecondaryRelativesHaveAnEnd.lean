import VerifiedTalmud.Catalog
/-! 22a:5–6. The flag reads third and fourth as from there onward. Rav Kahana, whom he asks, is not linked because the catalog has several of that name. The first flag marks the in-laws’ line, counted to the fourth generation; one’s own line is counted to the third. Read as exact, the list stops; read as onward, it does not. -/
namespace Talmud.SecondaryRelativesHaveAnEnd
open Catalog

def paragraph5 : List String := ["א\"ל", "רב", "אשי", "לרב", "כהנא", "שניות", "דבי", "רבי", "חייא", "יש", "להן", "הפסק", "או", "אין", "להם", "הפסק"]
def paragraph6 : List String := ["ת\"ש", "דאמר", "רב", "ד'", "נשים", "יש", "להם", "הפסק", "ותו", "לא", "דלמא", "כי", "קאמר", "רב", "לההיא", "מתניתא", "ת\"ש", "שלישי", "ורביעי", "שלישי", "ורביעי", "אין", "טפי", "לא", "דלמא", "משלישי", "ואילך", "מרביעי", "ואילך"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenGen (inLaw : Bool) (g : Nat) (onward : Bool) : Bool := if onward then decide (g ≥ (if inLaw then 4 else 3)) else decide (g = (if inLaw then 4 else 3))

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 8).take 1 = ["חייא"]) else
  if p = «rav» then decide ((words.drop 17).take 2 = ["דאמר", "רב"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 11 = ["שניות", "דבי", "רבי", "חייא", "יש", "להן", "הפסק", "או", "אין", "להם", "הפסק"]) ∧
    (forbiddenGen false 4 o = o ∧ forbiddenGen true 4 o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 35).take 10 = ["שלישי", "ורביעי", "אין", "טפי", "לא", "דלמא", "משלישי", "ואילך", "מרביעי", "ואילך"]) ∧
    (forbiddenGen false 3 false = true ∧ forbiddenGen false 5 false = false ∧ forbiddenGen false 5 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondaryRelativesHaveAnEnd
