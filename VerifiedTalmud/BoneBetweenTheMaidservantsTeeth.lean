import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:5. The first flag says something was found between her teeth, the second that it interposed. A bone was found between her teeth, so the immersion was invalid. Ravin bar Rav Adda reports it from Rabbi Yitzḥak, the Amora. Only an interposing object in a place that must be reachable by water invalidates the immersion. -/
namespace Talmud.BoneBetweenTheMaidservantsTeeth
open Catalog

def words : List String := ["אמר", "רבין", "בר", "רב", "אדא", "אמר", "רבי", "יצחק", "מעשה", "בשפחתו", "של", "רבי", "שטבלה", "ועלתה", "ונמצא", "לה", "עצם", "חוצץ", "בין", "שיניה", "והצריכה", "רבי", "טבילה", "אחרת"]

abbrev reimmersion (betweenTeeth interposes : Bool) : Bool := betweenTeeth && interposes

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((words.drop 1).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 7).take 1 = ["יצחק"]) else
  if p = «rabi» then decide ((words.drop 20).take 2 = ["והצריכה", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 6 = ["ונמצא", "לה", "עצם", "חוצץ", "בין", "שיניה"]) ∧
    (reimmersion true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 20).take 4 = ["והצריכה", "רבי", "טבילה", "אחרת"]) ∧
    (reimmersion a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BoneBetweenTheMaidservantsTeeth
