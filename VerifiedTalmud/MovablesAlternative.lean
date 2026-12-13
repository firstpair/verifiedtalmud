import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 99a:9. One reading invokes Rabbi Meir on movables. Another treats the asset as land.
MODEL: Compare explanations of a marriage-settlement lien. Assume land is chargeable and allow the general movables premise to vary.
-/
namespace Talmud.MovablesAlternative
open Catalog

def test (v : Person) (movable movableLien : Prop) := v=«rabbi-meir» ∧ (movable → movableLien)

theorem diagnosis (m l : Prop) (h : test «rabbi-meir» m l) (k : ¬l) :
    ¬m := by
  simp [test] at * <;> grind

theorem independence (m : Prop) :
    (test «rabbi-meir» m True ∧ test «rabbi-meir» m False) ↔ ¬m := by
  simp [test] at * <;> grind

end Talmud.MovablesAlternative
