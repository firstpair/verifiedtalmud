import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 76b:3-6. Rabbi Jeremiah’s reply concerning Rav is reformulated as separation resembling two pots.
MODEL: Model two independent concerns, flavor transfer f and confusion of the offerings b. Compare the final reconstruction retaining both with a flavor-only account. The cited separation removes only the former.
-/
namespace Talmud.SeparateRoastingObjections
open Catalog

def test (v w : Person) (f b r : Prop) := v=«rabbi-yirmeyah» ∧ w=«rav» ∧ (f ∨ r ∧ b)

theorem criterion (f b : Prop) :
    test «rabbi-yirmeyah» «rav» f b True ∧ ¬test «rabbi-yirmeyah» «rav» f b False ↔ ¬f ∧ b := by
  simp [test,«rabbi-yirmeyah»,«rav»] at * <;> grind

theorem boundary (f b : Prop) (q : test «rabbi-yirmeyah» «rav» f b True) :
    ¬test «rabbi-yirmeyah» «rav» False b True ↔ f ∧ ¬b := by
  simp [test,«rabbi-yirmeyah»,«rav»] at * <;> grind

end Talmud.SeparateRoastingObjections
