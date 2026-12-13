import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 23b:14. The court of Solomon faces the objection that apparent maternal concern might be strategic.
MODEL: Represent the observed plea as explained by maternity or strategy. Treat the reported voice as independent confirmation for the argument, without excluding mixed motives.
-/
namespace Talmud.SolomonMotiveChallenge
open Catalog

def test (v : Person) (m s c : Prop) := v=«king-solomon» ∧ ((m ∨ s) ∧ (c → m))

theorem criterion (s c : Prop) :
    test «king-solomon» True s c ∧ test «king-solomon» False s c ↔ s ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (m c : Prop) :
    test «king-solomon» m True c ∧ ¬test «king-solomon» m False c ↔ ¬m ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.SolomonMotiveChallenge
