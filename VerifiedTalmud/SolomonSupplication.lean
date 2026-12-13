import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 29a:12. Ḥelbo links the fast blessings to Solomon’s twenty-four songs. The reply limits the analogy to a day of mercy.
MODEL: Compare a count-only analogy with one also requiring the matching occasion.
-/
namespace Talmud.SolomonSupplication
open Catalog

def test (v : Person) (model : Person) (strict mercy : Prop) (ordinary extra : Nat) := v=«rabbi-helbo» ∧ model=«king-solomon» ∧ ordinary+extra=24 ∧ (strict → mercy)

theorem criterion (m : Prop) (o e : Nat) :
    test «rabbi-helbo» «king-solomon» False m o e ∧ ¬test «rabbi-helbo» «king-solomon» True m o e ↔ o+e=24 ∧ ¬m := by
  simp [test,«rabbi-helbo»,«king-solomon»] at * <;> grind

theorem boundary (m : Prop) (o e : Nat) (_h : test «rabbi-helbo» «king-solomon» True m o e) :
    m ∧ o≤24 ∧ e=24-o := by
  simp [test,«rabbi-helbo»,«king-solomon»] at * <;> grind

end Talmud.SolomonSupplication
