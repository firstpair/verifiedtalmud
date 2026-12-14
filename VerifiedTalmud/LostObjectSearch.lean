import VerifiedTalmud.Catalog
/-! 31b:13. A true flag marks the party who lost something. The parable explains an asymmetry by an asymmetry of loss. The model covers the parable only. -/
namespace Talmud.LostObjectSearch
open Catalog

def words : List String := ["שאלו", "תלמידיו", "את", "רבי", "דוסתאי", "ברבי", "ינאי", "מפני", "מה", "איש", "מחזר", "על", "אשה", "ואין", "אשה", "מחזרת", "על", "איש", "משל", "לאדם", "שאבד", "לו", "אבידה", "מי", "מחזר", "על", "מי", "בעל", "אבידה", "מחזיר", "על", "אבידתו"]

abbrev seeks (lostSomething : Bool) := lostSomething

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dostai-b-r-yannai» then decide ((words.drop 4).take 3 = ["דוסתאי", "ברבי", "ינאי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-dostai-b-r-yannai» = true ∧
     (words.drop 27).take 5 = ["בעל", "אבידה", "מחזיר", "על", "אבידתו"]) ∧
    (seeks l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-dostai-b-r-yannai» = true ∧
     (words.drop 9).take 9 = ["איש", "מחזר", "על", "אשה", "ואין", "אשה", "מחזרת", "על", "איש"]) ∧
    (seeks a ≠ seeks b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LostObjectSearch
