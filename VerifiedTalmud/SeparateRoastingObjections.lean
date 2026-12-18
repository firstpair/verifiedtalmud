import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 76b:3-6. Rabbi Jeremiah’s reply concerning Rav is reformulated as separation resembling two pots.
MODEL: Model two independent concerns, flavor transfer f and confusion of the offerings b. Compare the final reconstruction retaining both with a flavor-only account. The cited separation removes only the former.
-/
namespace Talmud.SeparateRoastingObjections
open Catalog

def test (v w : Person) (f b r : Prop) := v=«rabbi-yirmeyah» ∧ w=«rav» ∧ (f ∨ r ∧ b)

def attribution3 : List String := ["מיתיבי", "אין", "צולין", "שני", "פסחים", "כאחד", "מפני", "התערובת", "מאי", "לאו", "תערובת", "טעמים", "וקשיא", "ללוי", "לא", "מפני", "תערובת", "גופין"]

def participant (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((attribution3.drop 13).take 1 = ["ללוי"]) else
  false

theorem criterion (f b : Prop) :
    (participant «levi-b-sisi» = true) ∧
    (test «rabbi-yirmeyah» «rav» f b True ∧ ¬test «rabbi-yirmeyah» «rav» f b False ↔ ¬f ∧ b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yirmeyah»,«rav»] at * <;> grind

theorem boundary (f b : Prop) (q : test «rabbi-yirmeyah» «rav» f b True) :
    (participant «levi-b-sisi» = true) ∧
    (¬test «rabbi-yirmeyah» «rav» False b True ↔ f ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yirmeyah»,«rav»] at * <;> grind

end Talmud.SeparateRoastingObjections
