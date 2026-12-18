import VerifiedTalmud.Catalog
/-! 3b:21. At 3b:20 Reish Lakish reads Rabbi Akiva as requiring at least a small act. Abstract from all other conditions. The two flags record recognition of the movement in each example as a minor act. The second concerns movement of the lips. -/
namespace Talmud.TheSmallActInTwoExamples
open Catalog

def words : List String := ["בעל", "אוב", "מאי", "מעשה", "אית", "ביה", "הקשת", "זרועותיו", "הוי", "מעשה", "מגדף", "מאי", "מעשה", "אית", "ביה", "עקימת", "שפתיו", "הוי", "מעשה"]

def context3bp20 : List String := ["ור\"ל", "נהי", "דר\"ע", "לא", "בעי", "מעשה", "רבה", "מעשה", "זוטא", "בעי"]
abbrev qualifies2002 (major minor allowMinor : Bool) := major || (minor && allowMinor)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context3bp20.drop 0).take 1 = ["ור\"ל"]) else
  if p = «rabbi-akiva» then decide ((context3bp20.drop 2).take 1 = ["דר\"ע"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 10 = ["בעל", "אוב", "מאי", "מעשה", "אית", "ביה", "הקשת", "זרועותיו", "הוי", "מעשה"]) ∧
    (qualifies2002 a b true ≠ qualifies2002 a b false ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 9 = ["מגדף", "מאי", "מעשה", "אית", "ביה", "עקימת", "שפתיו", "הוי", "מעשה"]) ∧
    ((qualifies2002 false x true && qualifies2002 false y true) = true ↔ x = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TheSmallActInTwoExamples
