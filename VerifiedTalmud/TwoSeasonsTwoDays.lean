import VerifiedTalmud.Catalog
/-! 42a:18. Each season counts as three months. Keep the additional days in a separate coordinate. Reading each plural at its minimum gives six months and two days. The calculation represents the exegesis. -/
namespace Talmud.TwoSeasonsTwoDays
open Catalog

def words : List String := ["שנאמר", "(שמואל", "א", "א,", "כ)", "ויהי", "לתקופות", "הימים", "מיעוט", "תקופות", "ב'", "מיעוט", "ימים", "ב'"]

def duration (seasons days : Nat) : Nat × Nat := (3 * seasons, days)
def meetsPlurals (seasons days : Nat) : Prop := 2 ≤ seasons ∧ 2 ≤ days

theorem textualCase (s d : Nat) :
    ((words.drop 8).take 3 = ["מיעוט", "תקופות", "ב'"]) ∧
    (meetsPlurals s d → 6 ≤ (duration s d).1 ∧ 2 ≤ (duration s d).2) := by
  refine ⟨by decide, ?_⟩
  simp only [meetsPlurals, duration]
  omega

theorem consequence  :
    ((words.drop 11).take 3 = ["מיעוט", "ימים", "ב'"]) ∧
    (duration 2 2 = (6, 2)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSeasonsTwoDays
