import VerifiedTalmud.Catalog

namespace Talmud.YearEndWarning
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:1:10.
MODELING: Take Haggai’s report of Elazar as two conditional warnings, not empirical predictions. -/

def report (p : Person) (early : Prop) (late : Prop) (care : Prop) (loss : Prop) := p=«rabbi-haggai» ∧ (¬early → late) ∧ (¬care → loss)

theorem quietFinish (early : Prop) (late : Prop) (care : Prop) (loss : Prop) : report «rabbi-haggai» early late care loss → ¬late → ¬loss → early ∧ care := by
  unfold report at *
  grind

theorem converseFails (early : Prop) (care : Prop) : early → care → ∀ a b : Prop, report «rabbi-haggai» early a care b := by
  unfold report at *
  grind

end Talmud.YearEndWarning
