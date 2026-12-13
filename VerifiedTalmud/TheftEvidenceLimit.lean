import VerifiedTalmud.Catalog
/-! 75a:18. EVIDENCE Two witnesses establish the theft. A single witness or admission establishes no enhanced penalty for the subsequent act. -/
namespace Talmud.TheftEvidenceLimit
open Catalog

inductive Evidence where | one | self deriving DecidableEq
def payment (p : Person) (_ : Evidence) (value : Nat) := if p = «rav-ashi» then 2*value else 0

theorem unchanged (n : Nat) :
    payment «rav-ashi» .one n = payment «rav-ashi» .self n ∧ payment «rav-ashi» .one n = n+n := by
  simp [payment]; omega

theorem exclusions (e : Evidence) (n : Nat) (h : 0 < n) :
    payment «rav-ashi» e n < 4*n ∧ 5*n - payment «rav-ashi» e n = 3*n := by
  simp [payment]; omega

end Talmud.TheftEvidenceLimit
