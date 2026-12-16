import VerifiedTalmud.Catalog
/-! 21a:9. The continuation on 21b describes the display to pilgrims. For an item normally inside, public display supplies the missing visibility. Read Reish Lakish’s exposition with the next page. Lifting for display both defeats the fixed-place objection and makes the bread visible. Assume lifting here is for display. -/
namespace Talmud.TheVisibleMiracleOfTheTable
open Catalog

def words : List String := ["ניסי", "דבראי", "קא", "חשיב", "ניסי", "דגואי", "לא", "קא", "חשיב", "אי", "הכי", "לחם", "הפנים", "נמי", "ניסי", "דגואי", "הוא", "לחם", "הפנים", "ניסי", "דבראי", "הוא", "דאמר", "ריש", "לקיש", "מאי", "דכתיב", "(ויקרא", "כד,", "ו)", "על", "השלחן", "הטהור", "טהור", "מכלל", "שהוא", "טמא"]

abbrev visible332 (outside displayed : Bool) := outside || displayed
abbrev fixed332 (lifted fixedPlace : Bool) := fixedPlace && !lifted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["ניסי", "דבראי", "קא", "חשיב"] ∧
     (words.drop 17).take 5 = ["לחם", "הפנים", "ניסי", "דבראי", "הוא"]) ∧
    (visible332 false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 4 = ["ריש", "לקיש", "מאי", "דכתיב"] ∧
     (words.drop 30).take 3 = ["על", "השלחן", "הטהור"]) ∧
    ((fixed332 l true = false ∧ visible332 false l = true) ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheVisibleMiracleOfTheTable
