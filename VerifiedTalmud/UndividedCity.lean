import VerifiedTalmud.Catalog

namespace Talmud.UndividedCity
open Catalog

/- SOURCE: Bava Kamma 82b:2–3.
MODELING: The ordinance attributed to Ezra in the surrounding list extends immersion to study beyond teruma and sacred food. Test the two legal layers only. -/

def undividedCity (p : Person) (teruma : Prop) (sacred : Prop) (study : Prop) := p=«ezra» ∧ (teruma ∨ sacred ∨ study)

theorem criterion (teruma : Prop) (sacred : Prop) (study : Prop) : undividedCity «ezra» teruma sacred study ∧ ¬(teruma ∨ sacred) ↔ study ∧ ¬teruma ∧ ¬sacred := by
  unfold undividedCity at *
  grind

theorem consequence (teruma : Prop) (sacred : Prop) (study : Prop) : undividedCity «ezra» teruma sacred study ↔ undividedCity «ezra» sacred teruma study := by
  unfold undividedCity at *
  grind

end Talmud.UndividedCity
