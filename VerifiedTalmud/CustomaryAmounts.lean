import VerifiedTalmud.Catalog

namespace Talmud.CustomaryAmounts
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 6:4:1–3.
MODELING: Treat the unqualified Rabban Shimon ben Gamliel as the second in this Mishnaic usage. For a hypothetical local linear custom, parameterize coin valuation and box allowance independently. Restrict to no overriding stipulation and whole units of the stated bases. -/

def total (p : Person) (r b coins minas : Nat) :=
  if p = «rabban-shimon-b-gamliel-(ii)» then r*coins + b*minas else 0
def fixed (x y : Nat) := 6*x + 10*y

theorem agreement (r b : Nat) :
    (∀ x y, total «rabban-shimon-b-gamliel-(ii)» r b x y = fixed x y)
      ↔ r = 6 ∧ b = 10 := by
  simp only [total,fixed,eq_self,ite_true]
  constructor
  · intro h
    exact ⟨by simpa using h 1 0,by simpa using h 0 1⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem cancellation (x y : Nat) :
    total «rabban-shimon-b-gamliel-(ii)» 7 9 x y = fixed x y ↔ x = y := by
  simp [total,fixed]
  <;> omega

theorem scaleCash (n : Nat) :
    total «rabban-shimon-b-gamliel-(ii)» 6 10 (125*n) 0 = 750*n ∧
      4*(125*n) = 500*n := by
  simp [total]
  <;> omega

end Talmud.CustomaryAmounts
