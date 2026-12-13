import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 56b:9. Yehoshua ben Petter Rosh presents the rule, Meir objects.
MODEL: Corpse impurity only. Meir supplies a lower bound when the creeping-animal analogy is accepted, not an unrestricted converse.
-/
namespace Talmud.EntryObjection
open Catalog

def fits (v : Person) (shaves analogy liable : Prop) :=
  (v = «rabbi-yehoshua-b-petter-rosh» → (liable ↔ shaves)) ∧
  (v = «rabbi-meir» → analogy → liable)

theorem compatible (s a : Prop) :
    (∃ l, fits «rabbi-yehoshua-b-petter-rosh» s a l ∧ fits «rabbi-meir» s a l) ↔
    (a → s) := by
  simp [fits, «rabbi-yehoshua-b-petter-rosh», «rabbi-meir»]
  exact ⟨fun ⟨_,h,k⟩ x => h.mp (k x), fun h => ⟨s,Iff.rfl,h⟩⟩

theorem opposed (l : Prop) :
    fits «rabbi-yehoshua-b-petter-rosh» False True l ↔ ¬fits «rabbi-meir» False True l := by
  simp [fits, «rabbi-yehoshua-b-petter-rosh», «rabbi-meir»]

end Talmud.EntryObjection
