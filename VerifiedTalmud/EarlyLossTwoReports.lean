import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 36b:12-15. Rav Mesharshiya’s report from Rava differs from the other report on a woman betrothed to a priest.
MODEL: Restrict to the only child and subsequent betrothal. First flag selects Rav Mesharshiya’s report. Count completed days and record the stated halitza requirement on the early-loss ground alone.
-/
namespace Talmud.EarlyLossTwoReports
open Catalog

def test (v w : Person) (m p : Prop) (d : Nat) := v=«rava» ∧ w=«rav-mesharshiya» ∧ (d<30 ∧ (m ∨ ¬p))

theorem criterion (d : Nat) (p : Prop) :
    test «rava» «rav-mesharshiya» True p d ∧ ¬test «rava» «rav-mesharshiya» False p d ↔ p ∧ d<30 := by
  simp [test,«rava»,«rav-mesharshiya»] at * <;> grind

theorem boundary (d : Nat) (m p : Prop) (h : test «rava» «rav-mesharshiya» m p d) :
    ¬test «rava» «rav-mesharshiya» m p (d+1) ↔ d=29 := by
  simp [test,«rava»,«rav-mesharshiya»] at * <;> grind

end Talmud.EarlyLossTwoReports
