import VerifiedTalmud.Catalog
/-! 74a:7–8. CORRECTION Compare the initial reading of Rav’s teaching with the Gemara’s restatement for entire groups of forty and sixty. -/
namespace Talmud.SeparatedRings
open Catalog

inductive Portion where | one | entire deriving DecidableEq
def initial (p : Person) (n : Nat) := p = «rav» ∧ n = 60
def finalRule (p : Person) (n : Nat) (s : Portion) := p = «rav» ∧ n = 60 ∧ s = .entire

theorem correction (n : Nat) (s : Portion) :
    (initial «rav» n ∧ ¬finalRule «rav» n s) ↔ n = 60 ∧ s = .one := by
  cases s <;> simp [initial,finalRule]

theorem majorityGroup (n : Nat) (h : n = 40 ∨ n = 60) :
    finalRule «rav» n .entire ↔ 100-n < n := by
  simp [finalRule]; omega

end Talmud.SeparatedRings
