import VerifiedTalmud.Catalog

namespace Talmud.CalendsExperience
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:2:3.
MODELING: Rav’s account requires Adam’s surprise. Encode the objection that a Nisan creation would already have acquainted him with the cycle. -/

def story (p : Person) (knew : Prop) (surprise : Prop) := p=rav ∧ surprise ∧ ¬knew

def cycle (p : Person) (nisan : Prop) (knew : Prop) := p=«adam» ∧ (nisan → knew)

theorem seasonInference (nisan : Prop) (tishri : Prop) (knew : Prop) (surprise : Prop) : story rav knew surprise → cycle «adam» nisan knew → nisan ∨ tishri → tishri ∧ ¬nisan := by
  unfold story cycle at *
  grind

theorem needAlternatives  : story rav False True ∧ cycle «adam» False False ∧ ¬cycle «adam» True False := by
  unfold story cycle at *
  grind

end Talmud.CalendsExperience
