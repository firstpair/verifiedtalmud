import VerifiedTalmud.Catalog
/-! 14a:6–7. The first flag marks produce that grows on the past year’s water, as grain and wine do. Both readings exclude vegetables, which are tithed for the coming year. The second speaker is abbreviated in the text and is not named. -/
namespace Talmud.ThreshingFloorAndVegetables
open Catalog

def paragraph6 : List String := ["תניא", "רבי", "יוסי", "הגלילי", "אומר", "(דברים", "טז,", "יג)", "באספך", "מגרנך", "ומיקבך", "מה", "גורן", "ויקב", "מיוחדין", "שגדילין", "על", "מי", "שנה", "שעברה", "ומתעשרין", "לשנה", "שעברה", "אף", "כל", "שגדילין", "על", "מי", "שנה", "שעברה", "מתעשרין", "לשנה", "שעברה", "יצאו", "ירקות", "שגדילין", "על", "מי", "שנה", "הבאה", "ומתעשרין", "לשנה", "הבאה"]
def paragraph7 : List String := ["ר\"ע", "אומר", "באספך", "מגרנך", "ומיקבך", "מה", "גורן", "ויקב", "מיוחדין", "שגדילין", "על", "רוב", "מים", "ומתעשרין", "לשנה", "שעברה", "אף", "כל", "שגדילין", "על", "רוב", "מים", "מתעשרין", "לשנה", "שעברה", "יצאו", "ירקות", "שגדילין", "על", "כל", "מים", "ומתעשרין", "לשנה", "הבאה"]

def words : List String := paragraph6 ++ paragraph7
abbrev tithedForPastYear (grainOrWine vegetable : Bool) := grainOrWine && !vegetable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 15).take 8 = ["שגדילין", "על", "מי", "שנה", "שעברה", "ומתעשרין", "לשנה", "שעברה"]) ∧
    (tithedForPastYear g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 68).take 9 = ["יצאו", "ירקות", "שגדילין", "על", "כל", "מים", "ומתעשרין", "לשנה", "הבאה"]) ∧
    (tithedForPastYear g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ThreshingFloorAndVegetables
