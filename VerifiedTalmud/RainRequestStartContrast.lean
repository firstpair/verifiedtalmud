import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 4b:12-13. Rabban Gamliel’s seventh of Marḥeshvan contrasts with the anonymous third. Asi offers a distinction between request and mention.
MODEL: Model only the two request dates in that month and allow an earlier, independent start for mention.
-/
namespace Talmud.RainRequestStartContrast
open Catalog

def test (v : Person) (anonymousRule : Prop) (day : Nat) := v=«rabban-gamliel» ∧ (7≤day ∨ anonymousRule ∧ 3≤day)

theorem criterion (d : Nat) :
    test «rabban-gamliel» True d ∧ ¬test «rabban-gamliel» False d ↔ 3≤d ∧ d<7 := by
  simp [test] at * <;> grind

theorem boundary (d k : Nat) (_h : test «rabban-gamliel» True d) :
    (test «rabban-gamliel» False (d+k) ↔ test «rabban-gamliel» True (d+k)) ↔ 7-d≤k := by
  simp [test] at * <;> grind

end Talmud.RainRequestStartContrast
