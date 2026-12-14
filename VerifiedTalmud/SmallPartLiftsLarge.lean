import VerifiedTalmud.Catalog
/-! 128a:1. The flag records whether the larger part rises when the smaller is held. Apply the test to each piece independently. -/
namespace Talmud.SmallPartLiftsLarge
open Catalog

def words : List String := ["רבי", "מאיר", "אומר", "אם", "אוחז", "בקטן", "וגדול", "עולה", "עמו", "הרי", "הוא", "כמוהו", "ואם", "לאו", "אינו", "כמוהו"]

abbrev like (lifts : Bool) := lifts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 9 = ["אם", "אוחז", "בקטן", "וגדול", "עולה", "עמו", "הרי", "הוא", "כמוהו"]) ∧
    (like l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 4 = ["ואם", "לאו", "אינו", "כמוהו"]) ∧
    ((like a && like b) = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SmallPartLiftsLarge
