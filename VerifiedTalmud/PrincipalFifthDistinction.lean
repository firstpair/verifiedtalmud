import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:8. The discussion tests a sacrificial explanation of the added fifth under Resh Lakish and challenges extension to the principal.
MODEL: Record the alternative fine argument as a conditional chain. Let p and f denote classification as fines, d acceptance of the principal evidence, and s a proposed sacrificial status for the fifth. Assume a fine excludes this sacrificial classification.
-/
namespace Talmud.PrincipalFifthDistinction
open Catalog

def test (v : Person) (p f d s : Prop) := v=«rabbi-shimon-b-lakish» ∧ ((d → p) ∧ (p → f) ∧ (f → ¬s))

theorem criterion (p f d s : Prop) (q : test «rabbi-shimon-b-lakish» p f d s) :
    (d → ¬s) ∧ (s → ¬p ∧ ¬d) := by
  simp [test] at * <;> grind

theorem boundary (p f d s : Prop) (q : test «rabbi-shimon-b-lakish» p f d s) :
    test «rabbi-shimon-b-lakish» p f True False ↔ p := by
  simp [test] at * <;> grind

end Talmud.PrincipalFifthDistinction
