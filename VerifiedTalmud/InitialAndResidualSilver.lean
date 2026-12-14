import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:1:19. Rabbi Jacob bar Aha explains the conflicting currency standards by initial sale and residual payment.
MODEL: Use perutot and a variable dinar value d above one. Compare a minimum of one dinar with a last payment of one peruta.
-/
namespace Talmud.InitialAndResidualSilver
open Catalog

def test (v : Person) (f : Prop) (d x : Nat) := v=«rabbi-yaakov-b-acha» ∧ (0<x ∧ (f → d≤x))

theorem criterion (d x : Nat) :
    test «rabbi-yaakov-b-acha» False d x ∧ ¬test «rabbi-yaakov-b-acha» True d x ↔ 1≤x ∧ x<d := by
  simp [test] at * <;> grind

theorem boundary (d x k : Nat) (h : test «rabbi-yaakov-b-acha» False d x) :
    test «rabbi-yaakov-b-acha» True d (x+k) ↔ d-x≤k := by
  simp [test] at * <;> grind

end Talmud.InitialAndResidualSilver
