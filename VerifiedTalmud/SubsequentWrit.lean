import VerifiedTalmud.Catalog

namespace Talmud.SubsequentWrit
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:5:1.
MODELING: Apply Eleazar ben Matthias’s husband requirement to the mistaken betrothal case alone. Treat other grounds of priestly disqualification as independent. -/

def barred (p : Person) (other writ husband : Prop) :=
 other ∨ (p=«rebbi-eleazar-b-matthias» ∧ writ ∧ husband)

theorem gap (o w h : Prop) : barred «rebbi-eleazar-b-matthias» o w h ∧ ¬o ↔ w ∧ h ∧ ¬o := by
  unfold barred at *
  grind

theorem same (o w : Prop) : barred «rebbi-eleazar-b-matthias» o w False ↔ barred «rebbi-eleazar-b-matthias» o False False := by
  unfold barred at *
  grind

end Talmud.SubsequentWrit
