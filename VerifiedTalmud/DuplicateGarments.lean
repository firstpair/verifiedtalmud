import VerifiedTalmud.Catalog

namespace Talmud.DuplicateGarments
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 10:13:2.
MODELING: Jacob bar Aha transmits Hanina’s interposition condition through Yasa. Use the Hebrew patronymic. Leave the separate belt question open by comparing the name and clothing tests with interposition held fixed. -/

def barred (reporter : Person) (gap named worn byName : Prop) :=
 reporter=«rabbi-yaakov-b-acha» ∧ (gap ∨ (byName ∧ named) ∨ (¬byName ∧ worn))

theorem gap (g n w : Prop) : barred «rabbi-yaakov-b-acha» g n w True ∧ ¬barred «rabbi-yaakov-b-acha» g n w False ↔ ¬g ∧ n ∧ ¬w := by
  unfold barred at *
  grind

theorem common (g n w : Prop) : barred «rabbi-yaakov-b-acha» g n w True ∧ barred «rabbi-yaakov-b-acha» g n w False ↔ g ∨ (n ∧ w) := by
  unfold barred at *
  grind

end Talmud.DuplicateGarments
