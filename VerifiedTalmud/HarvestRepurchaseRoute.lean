import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:6:4-5. Rabbi Ila’s field-purchase discussion is followed by the case of an owner buying back a sold harvest.
MODEL: Compare the land-plus-crop rationale with the market objection. Restrict repurchase to the original crop and exclude a separately disqualified payment. No ruling on grain at the market by itself.
-/
namespace Talmud.HarvestRepurchaseRoute
open Catalog

def test (v : Person) (l c r d : Prop) := v=«rabbi-ila-jerusalem» ∧ (l ∧ (c ∨ r) ∧ ¬d)

theorem criterion (l c d : Prop) :
    test «rabbi-ila-jerusalem» l c True d ∧ ¬test «rabbi-ila-jerusalem» l c False d ↔ l ∧ ¬c ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (c r d : Prop) :
    test «rabbi-ila-jerusalem» True c r d ∧ ¬test «rabbi-ila-jerusalem» False c r d ↔ (c ∨ r) ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.HarvestRepurchaseRoute
