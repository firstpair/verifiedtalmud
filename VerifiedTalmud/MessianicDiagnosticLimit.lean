import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 93b:7-8. Rava interprets the prophetic image as a capacity to judge without sight.
MODEL: Reconstruct the test applied to Bar Koziva as a necessary condition, with the further requirement that positive performance would demonstrate that capacity. The report treats failure as decisive only if a capable candidate would succeed.
-/
namespace Talmud.MessianicDiagnosticLimit
open Catalog

def test (v : Person) (m c g : Prop) := v=«rava» ∧ ((m → c) ∧ (g → c))

theorem criterion (m c g : Prop) (h : test «rava» m c g) (p : ¬g) :
    ((c → g) → ¬m) ∧ test «rava» True True g := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (h : test «rava» True c False) :
    test «rava» False c True ∧ ¬test «rava» True (¬c) True := by
  simp [test] at * <;> grind

end Talmud.MessianicDiagnosticLimit
