import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 90a:3-5. Rav Pappa places the dispute over sacrificial parts outside and the dispute over loaves inside, distinguishing whether the object belongs to the sacrifice itself.
MODEL: All items previously left the courtyard. Record disagreement alone, not which side prevails.
-/
namespace Talmud.DisputeInversion
open Catalog

def test (v : Person) (part outside : Prop) := v=«rav-pappa» ∧ (part ↔ outside)

theorem switch (p o : Prop) :
    (test «rav-pappa» p o ↔ ¬test «rav-pappa» p (¬o)) := by
  simp [test] at * <;> grind

theorem reconcile (p q o r : Prop) (a : test «rav-pappa» p o) (b : test «rav-pappa» q r) :
    (p ↔ q) ↔ (o ↔ r) := by
  simp [test] at * <;> grind

end Talmud.DisputeInversion
