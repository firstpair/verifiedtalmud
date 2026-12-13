import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 29b:11. The three dates for restrictions on haircuts and washing in Av.
MODEL: Fix an Av date, using inclusive start and end of the fast week and including the fast day. Ignore Shabbat-specific meal allowances.
-/
namespace Talmud.AvWeekIntersection
open Catalog

def test (v : Person) (d s e f : Nat) := 1≤d ∧ d≤30 ∧ (v=«rabbi-meir» ∧ d≤f ∨ v=«rabbi-yehudah-b-ilai» ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ s≤d ∧ d≤e)

theorem criterion (d s e f : Nat) (h : test «rabbi-meir» d s e f) (k : f≤e) :
    test «rabban-shimon-b-gamliel-(ii)» d s e f ↔ s≤d := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (d s e f : Nat) (h : test «rabbi-yehudah-b-ilai» d s e f) (k : s≤f) :
    ¬test «rabbi-meir» d s e f ∧ ¬test «rabban-shimon-b-gamliel-(ii)» d s e f ↔ e<d ∧ f<d := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.AvWeekIntersection
