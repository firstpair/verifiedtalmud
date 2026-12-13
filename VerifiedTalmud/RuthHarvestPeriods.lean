import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 113b:11. Eleazar’s interpretation assigns eating to David and satisfaction to Solomon. The variant assigns eating to both.
MODEL: Test the two assignments of the eating clause, without assuming literal events in Ruth’s lifetime.
-/
namespace Talmud.RuthHarvestPeriods
open Catalog

def test (v : Person) (variant : Prop) (who : Person) := v=«rabbi-elazar-b-pedat» ∧ (who=«king-david» ∨ variant ∧ who=«king-solomon»)

theorem criterion (x : Person) :
    test «rabbi-elazar-b-pedat» True x ∧ ¬test «rabbi-elazar-b-pedat» False x ↔ x=«king-solomon» ∧ x≠«king-david» := by
  simp [test,«rabbi-elazar-b-pedat»,«king-david»,«king-solomon»] at * <;> grind

theorem boundary (x : Person) :
    test «rabbi-elazar-b-pedat» True x ∧ test «rabbi-elazar-b-pedat» False x ↔ x=«king-david» := by
  simp [test,«rabbi-elazar-b-pedat»,«king-david»,«king-solomon»] at * <;> grind

end Talmud.RuthHarvestPeriods
