import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 45a:7-10. The Gemara limits Rabbi Yehoshua ben Levi’s adverse characterization to priestly marriage while preserving his communal eligibility ruling.
MODEL: Use c for communal eligibility and p for priestly eligibility. Test the proposed inference using the widow analogy only when the stated maternal disqualification objection has been answered by m.
-/
namespace Talmud.TwoMarriageDomains
open Catalog

def test (v : Person) (c m p : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (c ∧ (m → ¬p))

theorem criterion (c p : Prop) :
    test «rabbi-yehoshua-b-levi» c False p ∧ ¬test «rabbi-yehoshua-b-levi» c True p ↔ c ∧ p := by
  simp [test] at * <;> grind

theorem boundary (c m p : Prop) (q : test «rabbi-yehoshua-b-levi» c m p) (h : m) :
    ¬(c ↔ p) ∧ ¬test «rabbi-yehoshua-b-levi» p m c := by
  simp [test] at * <;> grind

end Talmud.TwoMarriageDomains
