import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 30a:2-4. The answer under Rabbi’s maturity rule requires observing both personal and paternal terms in the uncertain middle case.
MODEL: Model two consecutive positive terms with no overlap. This is not a general rule about every transition.
-/
namespace Talmud.DoubleTerm
open Catalog

def test (v : Person) (own paternal elapsed : Nat) := v=«rabi» ∧ own+paternal≤elapsed

theorem joint (a b n : Nat) (h : test «rabi» a b n) :
    a≤n ∧ b≤n := by
  simp [test] at * <;> omega

theorem extra (a b : Nat) :
    test «rabi» a b (max a b) ↔ a=0 ∨ b=0 := by
  simp [test] at * <;> omega

end Talmud.DoubleTerm
