import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 49a:16. Rav’s account and the alternative wilderness comparison characterize Joab’s household in different ways.
MODEL: Model public access a separately from freedom from theft t and forbidden relationships r. The alternate reading is not necessarily Rav’s own.
-/
namespace Talmud.JoabWildernessReadings
open Catalog

def test (v w : Person) (u a r t : Prop) := v=«rav» ∧ w=«yoav» ∧ ((u ∧ a) ∨ (¬u ∧ r ∧ t))

theorem criterion (a r t : Prop) :
    test «rav» «yoav» True a r t ∧ ¬test «rav» «yoav» False a r t ↔ a ∧ (¬t ∨ ¬r) := by
  simp [test,«rav»,«yoav»] at * <;> grind

theorem boundary (a r : Prop) :
    test «rav» «yoav» False a r True ∧ ¬test «rav» «yoav» True a r True ↔ ¬a ∧ r := by
  simp [test,«rav»,«yoav»] at * <;> grind

end Talmud.JoabWildernessReadings
