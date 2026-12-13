import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:6:3. Rav Judah on the inner house and Phineas' reverse
comparison at the Exodus.
MODEL: ordinary paired dwellings with no independent exit from the
inner one. Compare sufficiency of contributions, not ritual identity.
-/
namespace Talmud.NestedHouses
open Catalog

def covers (view : Person) (inner outer : Prop) :=
  (view = «rav-yehudah-b-yechezkel» ∧ inner) ∨
  (view = «rabbi-pinchas» ∧ outer)

theorem reversal (i o : Prop) :
    covers «rav-yehudah-b-yechezkel» i o ↔ covers «rabbi-pinchas» o i := by
  simp [covers, «rav-yehudah-b-yechezkel»,«rabbi-pinchas»]

theorem separates (i o : Prop) :
    ¬(covers «rav-yehudah-b-yechezkel» i o ↔ covers «rabbi-pinchas» i o) ↔
      ((i ∨ o) ∧ ¬(i ∧ o)) := by
  simp [covers, «rav-yehudah-b-yechezkel»,«rabbi-pinchas»]
  grind

theorem noSymmetric (rule : Prop → Prop → Prop) (symm : ∀ i o, rule i o ↔ rule o i) :
    ¬∀ i o, rule i o ↔ covers «rav-yehudah-b-yechezkel» i o := by
  intro h
  have t := symm True False
  rw [h,h] at t
  simp [covers,«rav-yehudah-b-yechezkel»,«rabbi-pinchas»] at t

end Talmud.NestedHouses
