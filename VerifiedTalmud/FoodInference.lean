import VerifiedTalmud.Catalog

namespace Talmud.FoodInference
open Catalog

/- SOURCE: Chullin 34b:2–4.
MODELING: Hold third-degree food and the sacred target fixed. Compare the inference that only heave-standard preparation counts against the response treating sacred preparation as implicit. -/

def explicitCase (p : Person) (heave sacred : Prop) := p=«rav-zera» ∧ heave ∧ ¬sacred
def inclusive (p : Person) (heave sacred : Prop) := p=«rabbi-yannai» ∧ (heave ∨ sacred)

theorem gap (h s : Prop) (k : ¬(h ∧ s)) : inclusive «rabbi-yannai» h s ∧ ¬explicitCase «rav-zera» h s ↔ s := by
  unfold explicitCase inclusive at *
  grind

theorem subsetCase (h s : Prop) (a : explicitCase «rav-zera» h s) : inclusive «rabbi-yannai» h s := by
  unfold explicitCase inclusive at *
  grind

end Talmud.FoodInference
