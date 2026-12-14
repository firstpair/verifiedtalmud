import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 44a:1-2. The correction changes which entrance permits a four-handbreadth standard rather than four cubits.
MODEL: Use parameter c greater than one for handbreadths per cubit. Test the corrected reading for a bounded court only.
-/
namespace Talmud.GraveCourtEntrance
open Catalog

def test (side lenient : Prop) (x c : Nat) := 1<c ∧ (4*c≤x ∨ side ∧ lenient ∧ 4≤x)

theorem criterion (x c : Nat) (q : 1<c) :
    test True True x c ∧ ¬test True False x c ↔ 4≤x ∧ x<4*c := by
  simp [test] at * <;> grind

theorem boundary (x c : Nat) :
    test False True x c ↔ test True False x c := by
  simp [test] at * <;> grind

end Talmud.GraveCourtEntrance
