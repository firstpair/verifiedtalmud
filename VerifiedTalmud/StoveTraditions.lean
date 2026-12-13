import VerifiedTalmud.Catalog

namespace Talmud.StoveTraditions
open Catalog

/- SOURCE: Shabbat 37a:3–5.
MODELING: Compare Meir and Judah on leaving a pot on the prepared stove. The school selector stands for Beit Hillel when true, Beit Shammai otherwise. The food is water or a cooked dish. -/

def stoveTraditions (p : Person) (hill : Prop) (water : Prop) :=
 (p=«rabbi-meir» ∧ (hill ∧ water)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (hill ∨ water))

theorem contrast (hill : Prop) (water : Prop) : stoveTraditions «rabbi-yehudah-b-ilai» hill water ∧ ¬stoveTraditions «rabbi-meir» hill water ↔ (hill ∧ ¬water) ∨ (¬hill ∧ water) := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold stoveTraditions; grind

theorem intersection (hill : Prop) (water : Prop) : (stoveTraditions «rabbi-meir» hill water ↔ stoveTraditions «rabbi-yehudah-b-ilai» hill water) ↔ (hill ↔ water) := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold stoveTraditions; grind

end Talmud.StoveTraditions
