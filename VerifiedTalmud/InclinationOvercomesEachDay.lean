import VerifiedTalmud.Catalog
/-! 52a:13. A person’s inclination grows strong against him. The first flag marks the inclination, the second that it happens daily. Every day: over a week of seven days there are seven assaults, one per day. -/
namespace Talmud.InclinationOvercomesEachDay
open Catalog

def words : List String := ["אמר", "רבי", "יצחק", "יצרו", "של", "אדם", "מתגבר", "עליו", "בכל", "יום", "שנאמר", "(בראשית", "ו,", "ה)", "רק"]

abbrev overcomes (inclination daily : Bool) : Bool := inclination && daily
abbrev assaults (days : Nat) : Nat := days

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 2).take 1 = ["יצחק"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 5 = ["יצרו", "של", "אדם", "מתגבר", "עליו"]) ∧
    (overcomes true true = true ∧ overcomes i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 2 = ["בכל", "יום"]) ∧
    (assaults 7 = 7 ∧ assaults 30 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InclinationOvercomesEachDay
