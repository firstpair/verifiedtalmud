import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 76a:3-4. Rabban Shimon ben Gamliel speaks of special precision in commandments the Samaritans have adopted.
MODEL: Track adoption of two distinct practices and corresponding precision. Consider the reported knowledge objection only where precision would answer it. Do not assume adoption.
-/
namespace Talmud.AdoptedPracticePrecision
open Catalog

def test (v : Person) (a b p q : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ((a → p) ∧ (b → q))

theorem criterion (a b p q : Prop) (h : test «rabban-shimon-b-gamliel-(ii)» a b p q) (k : a) (l : ¬q) :
    p ∧ ¬b ∧ ¬test «rabban-shimon-b-gamliel-(ii)» b a p q := by
  simp [test] at * <;> grind

theorem boundary (a b p q : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» a b p q ∧ test «rabban-shimon-b-gamliel-(ii)» b a p q) ↔ ((a ∨ b) → p ∧ q) := by
  simp [test] at * <;> grind

end Talmud.AdoptedPracticePrecision
