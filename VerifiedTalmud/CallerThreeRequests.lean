import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:3:10. Rabbi Yehoshua the Southerner orders refusal, hesitation and acceptance on three calls.
MODEL: Place the responses in strict order at distinct positive request numbers without skipping beyond the third.
-/
namespace Talmud.CallerThreeRequests
open Catalog

def test (v : Person) (r h a : Nat) := v=«rebbi-joshua-the-southerner» ∧ (0<r ∧ r<h ∧ h<a ∧ a≤3)

theorem criterion (r h a : Nat) (q : test «rebbi-joshua-the-southerner» r h a) :
    r=1 ∧ h=2 ∧ a=3 := by
  simp [test] at * <;> grind

theorem boundary (r h a : Nat) (q : test «rebbi-joshua-the-southerner» r h a) (k : Nat) :
    test «rebbi-joshua-the-southerner» r (h+k) a ↔ k=0 := by
  simp [test] at * <;> grind

end Talmud.CallerThreeRequests
