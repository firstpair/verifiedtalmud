import VerifiedTalmud.Catalog

namespace Talmud.TemporaryNet
open Catalog

/- SOURCE: Sukkah 11a:6–8.
MODELING: Compare the suggested bed-only explanation to Rabbah bar Rav Huna’s application of Judah’s principle. Use only the temporary coverings under a permanent sukkah discussed here. -/

def permits (r p : Person) (temporary fixed : Prop) := r=«rabbah-b-rav-huna» ∧ p=«rabbi-yehudah-b-ilai» ∧ temporary ∧ fixed
def narrow (temporary fixed forInterior : Prop) := temporary ∧ fixed ∧ ¬forInterior

theorem gap (t f i : Prop) : permits «rabbah-b-rav-huna» «rabbi-yehudah-b-ilai» t f ∧ ¬narrow t f i ↔ t ∧ f ∧ i := by
  unfold permits narrow at *
  grind

theorem bed (t f : Prop) : permits «rabbah-b-rav-huna» «rabbi-yehudah-b-ilai» t f ↔ narrow t f False := by
  unfold permits narrow at *
  grind

end Talmud.TemporaryNet
