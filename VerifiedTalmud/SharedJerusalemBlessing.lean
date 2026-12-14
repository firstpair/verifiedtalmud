import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 48b:2. Rav Nahman distributes parts of the Jerusalem blessing between David and Solomon.
MODEL: Model the reported contributions rather than legal sufficiency. Track Israel, Jerusalem and Temple mentions separately.
-/
namespace Talmud.SharedJerusalemBlessing
open Catalog

def test (v : Person) (i j t : Prop) := v=«king-david» ∧ i ∧ j ∨ v=«king-solomon» ∧ t

theorem criterion (i j t : Prop) :
    (test «king-david» i j t ∨ test «king-solomon» i j t) ∧ ¬test «king-david» i j t ↔ t ∧ (¬i ∨ ¬j) := by
  simp [test,«king-david»,«king-solomon»] at * <;> grind

theorem boundary (i j t : Prop) (h : test «king-david» i j t) (k : test «king-solomon» i j t) :
    ¬test «king-david» i False t ∧ test «king-solomon» i False t ∧ test «king-david» i j False ∧ ¬test «king-solomon» i j False := by
  simp [test,«king-david»,«king-solomon»] at * <;> grind

end Talmud.SharedJerusalemBlessing
