import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 6:2:9. A reservation in a field sale is contrasted with Resh Lakish’s rejection of a separate sale of future tithes.
MODEL: Test support from the reservation route alone, assuming an effective condition must accompany the field sale. Leave the resale question open.
-/
namespace Talmud.ReservedFieldTithes
open Catalog

def test (v : Person) (field condition separate : Prop) := v=«rabbi-shimon-b-lakish» ∧ field ∧ condition ∧ ¬separate

theorem criterion (f c : Prop) :
    test «rabbi-shimon-b-lakish» f c False ∧ ¬test «rabbi-shimon-b-lakish» f c True ↔ f ∧ c := by
  simp [test] at * <;> grind

theorem boundary (f s : Prop) :
    test «rabbi-shimon-b-lakish» f True s ∧ ¬test «rabbi-shimon-b-lakish» f False s ↔ f ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.ReservedFieldTithes
