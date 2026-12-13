import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 37b:5-8. Rabbi Tarfon concedes repayment to both possible victims when the wrongdoer volunteers to satisfy Heaven.
MODEL: Generalize the hundred-dinar loss to any equal claim. Do not treat the voluntary excess as enforceable.
-/
namespace Talmud.UncertainRestoration
open Catalog

def test (v : Person) (claim budget : Nat) := v=«rabbi-tarfon» ∧ 2*claim≤budget

theorem band (c b : Nat) :
    (c≤b ∧ ¬test «rabbi-tarfon» c b) ↔ c≤b ∧ b-c<c := by
  simp [test] at * <;> omega

theorem largest (c b : Nat) :
    (test «rabbi-tarfon» c b ∧ ¬test «rabbi-tarfon» (c+1) b) ↔ c=b/2 := by
  simp [test] at * <;> omega

end Talmud.UncertainRestoration
