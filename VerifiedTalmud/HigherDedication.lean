import VerifiedTalmud.Catalog
/-! 11b:9. Preserve the alternative attribution. Compare only the four directed changes given in the passage. -/
namespace Talmud.HigherDedication
open Catalog

def words : List String := ["אמר", "אביי", "ואיתימא", "רבי", "זריקא", "תא", "שמע", "הבכור", "והמעשר", "ששחטן", "לשם", "שלמים", "כשרים", "שלמים", "ששחטן", "לשם", "בכור", "או", "לשם", "מעשר", "פסולין"]

inductive Kind where | first | tithe | peace deriving DecidableEq
def cited (p : Person) (a b : Kind) :=
  (p = «abaye» ∨ p = «rabbi-zerika») ∧ ((a = .peace ∧ b ≠ .peace) ∨ (a ≠ .peace ∧ b = .peace))
def fit (p : Person) (a b : Kind) := cited p a b ∧ b = .peace
theorem invariant (a b : Kind) : fit «abaye» a b ↔ fit «rabbi-zerika» a b := by
  simp [fit,cited]
theorem reversal (a b : Kind) (h : cited «abaye» a b) :
    fit «abaye» a b ↔ ¬ fit «rabbi-zerika» b a := by
  cases a <;> cases b <;> simp_all [fit,cited]
theorem two (a b : Kind) : fit «abaye» a b ↔ (a = .first ∨ a = .tithe) ∧ b = .peace := by
  cases a <;> cases b <;> simp [fit,cited]

end Talmud.HigherDedication
