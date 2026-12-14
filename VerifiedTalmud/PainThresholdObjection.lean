import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 39b:3. Abaye and Rava transmit analogies addressing an objection from observed discomfort.
MODEL: Model the distinction suggested in the explanation by a positive degree below a hypothetical liability threshold. No quantitative measure or ranking of analogies is claimed.
-/
namespace Talmud.PainThresholdObjection
open Catalog

def test (v w : Person) (d t : Nat) := v=«abaye» ∧ w=«rava» ∧ (0<d ∧ d<t)

theorem criterion (d t k : Nat) (h : test «abaye» «rava» d t) :
    ¬test «abaye» «rava» (d+k) t ↔ t-d≤k := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (d e t : Nat) (h : test «abaye» «rava» d t) (q : test «abaye» «rava» e t) (s : d≠e) :
    3≤t ∧ test «abaye» «rava» (max d e) t := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.PainThresholdObjection
