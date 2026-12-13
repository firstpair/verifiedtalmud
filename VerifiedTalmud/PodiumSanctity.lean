import VerifiedTalmud.Catalog

namespace Talmud.PodiumSanctity
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 3:1:7.
MODELING: Restrict Shmuel’s reported distinctions to the named podium group and lectern. Presence of synagogue sanctity does not automatically grant ark sanctity. -/

def classes (p : Person) (ark : Prop) (hall : Prop) (podium : Prop) (lectern : Prop) := p=«shmuel-(amora)» ∧ (podium ∨ lectern → hall ∧ ¬ark)

theorem refutingAnUpgrade (ark : Prop) (hall : Prop) (podium : Prop) (lectern : Prop) : classes «shmuel-(amora)» ark hall podium lectern → podium ∨ lectern → ¬(hall → ark) := by
  unfold classes at *
  grind

theorem limitsOfTheList (ark : Prop) (hall : Prop) (podium : Prop) (lectern : Prop) : classes «shmuel-(amora)» ark hall podium lectern → ark ∨ ¬hall → ¬podium ∧ ¬lectern := by
  unfold classes at *
  grind

end Talmud.PodiumSanctity
