import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 4b:1-2. The Sages’ earlier cutoff is explained as a precaution within Rabban Gamliel’s night-long period.
MODEL: Model strict midnight m and dawn d deadlines with the same starting point. Mark an additional delay k after returning home at t.
-/
namespace Talmud.MidnightGuardInterval
open Catalog

def test (v : Person) (m d t k : Nat) := v=«rabban-gamliel» ∧ (m<d ∧ t<m ∧ d≤t+k)

theorem criterion (m d t k : Nat) (q : test «rabban-gamliel» m d t k) :
    m-t<k ∧ d-t=(m-t)+(d-m) := by
  simp [test] at * <;> grind

theorem boundary (m d t k : Nat) (q : t<m) (h : m<d) :
    m≤t+k ∧ ¬test «rabban-gamliel» m d t k ↔ m-t≤k ∧ k<d-t := by
  simp [test] at * <;> grind

end Talmud.MidnightGuardInterval
