import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 21a:2. An alternative reading invokes Rabbi Akiva’s equal treatment of past and future oaths for offerings.
MODEL: Restrict to otherwise qualifying false oaths. Compare against a proposed future-only test. Track past and future as mutually exclusive descriptions and a common eligibility condition.
-/
namespace Talmud.TemporalOathParity
open Catalog

def test (v : Person) (p f q : Prop) := v=«rabbi-akiva» ∧ (q ∧ ((p ∨ f) ∧ ¬(p ∧ f)))

theorem criterion (p f q : Prop) :
    (test «rabbi-akiva» p f q ∧ ¬(q ∧ f)) ↔ q ∧ p ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (p f q : Prop) (h : test «rabbi-akiva» p f q) :
    test «rabbi-akiva» f p q ∧ ¬test «rabbi-akiva» p (¬f) q ∧ ¬test «rabbi-akiva» (¬p) f q := by
  simp [test] at * <;> grind

end Talmud.TemporalOathParity
