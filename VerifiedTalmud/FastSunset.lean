import VerifiedTalmud.Catalog

namespace Talmud.FastSunset
open Catalog

/- SOURCE: Taanit 12a:2–4.
MODELING: Hisda states a necessary sunset condition for a qualifying fast. The objections use fasting language for partial observances. Keep actual qualification separate from the use of that language and leave other conditions unspecified. -/

def compatible (p : Person) (sunset qualifies : Prop) :=
  p=«rav-chisda» ∧ (qualifies → sunset)
def challenge (spoken qualifies : Prop) := spoken → qualifies

theorem objection (s : Prop) : (∃ q : Prop, compatible «rav-chisda» False q ∧ challenge s q) ↔ ¬s := by
  unfold compatible challenge
  constructor
  · rintro ⟨q,h⟩; grind
  · intro k; exact ⟨False,by grind⟩

theorem underdetermined (s : Prop) : (compatible «rav-chisda» s True ∧ compatible «rav-chisda» s False) ↔ s := by
  unfold compatible; grind

end Talmud.FastSunset
