import VerifiedTalmud.Catalog
/-! 117a:8. The flags mark fat found in the ox, the sheep and the goat. The tail is found only in the sheep. Plain Rav Mari is the catalog’s rav-mari-b-rachel, the only entry so written. Forbidden fat is only what ox, sheep and goat have alike, so the tail is permitted. -/
namespace Talmud.FatCommonToOxSheepAndGoat
open Catalog

def words : List String := ["א\"ל", "רב", "מרי", "לרב", "זביד", "אי", "אליה", "איקראי", "חלב", "תיתסר", "באכילה", "א\"ל", "עליך", "אמר", "קרא", "(ויקרא", "ז,", "כג)", "כל", "חלב", "שור", "וכשב", "ועז", "דבר", "השוה", "בשור", "וכשב", "ועז"]

abbrev forbiddenFat (inOx inSheep inGoat : Bool) : Bool := inOx && inSheep && inGoat

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 1).take 2 = ["רב", "מרי"]) else
  if p = «rav-zevid» then decide ((words.drop 3).take 2 = ["לרב", "זביד"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 5).take 6 = ["אי", "אליה", "איקראי", "חלב", "תיתסר", "באכילה"]) ∧
    (forbiddenFat false true g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 23).take 5 = ["דבר", "השוה", "בשור", "וכשב", "ועז"]) ∧
    (forbiddenFat true true true = true ∧ forbiddenFat false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatCommonToOxSheepAndGoat
