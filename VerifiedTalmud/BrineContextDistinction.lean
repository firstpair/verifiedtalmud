import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 10:6:12. Rabbi Yose bar Abun distinguishes flavor in teruma from classification in a ritual bath even without changing thickness.
MODEL: Hold the physical sample fixed, let t mark teruma and f the presence of flavor, and model only relevance of this flavor criterion, not final validity.
-/
namespace Talmud.BrineContextDistinction
open Catalog

def test (v : Person) (t f : Prop) := v=«rebbi-yose-b-rebbu-abun» ∧ (t ∧ f)

theorem criterion (t f : Prop) :
    (test «rebbi-yose-b-rebbu-abun» t f ∧ ¬test «rebbi-yose-b-rebbu-abun» (¬t) f) ↔ t ∧ f := by
  simp [test] at * <;> grind

theorem boundary (t f g : Prop) :
    (test «rebbi-yose-b-rebbu-abun» t f ↔ test «rebbi-yose-b-rebbu-abun» t g) ↔ ¬t ∨ (f ↔ g) := by
  simp [test] at * <;> grind

end Talmud.BrineContextDistinction
