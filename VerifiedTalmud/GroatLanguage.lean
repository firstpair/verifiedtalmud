import VerifiedTalmud.Catalog

namespace Talmud.GroatLanguage
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:11:1–3.
MODELING: Keep Judah’s two reports distinct. For raw chewing the Mishnah permits the singular wording, while the baraita forbids it. In the baraita singular and plural exchange the roles of raw and prepared food. Yose notes the usage of wheat for white bread. -/

def bars (p : Person) (plural prepared : Prop) :=
  p=«rabbi-yehudah-b-ilai» ∧ (plural ↔ prepared)
def mishnaRaw (p : Person) (plural : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬plural

theorem reverse (p r : Prop) : bars «rabbi-yehudah-b-ilai» (¬p) r ↔ ¬bars «rabbi-yehudah-b-ilai» p r := by
  unfold bars at *
  grind

theorem conflict (p : Prop) : mishnaRaw «rabbi-yehudah-b-ilai» p ↔ bars «rabbi-yehudah-b-ilai» p False := by
  unfold bars mishnaRaw at *
  grind

end Talmud.GroatLanguage
