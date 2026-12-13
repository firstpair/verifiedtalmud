import VerifiedTalmud.Catalog

namespace Talmud.LevirExclusion
open Catalog
set_option autoImplicit false

def questions (p : Person) (f b h l : Prop) := p=«rav-ashi» ∧ ((f → h) ∧ (b → l) ∧ h ∧ ¬l)

theorem exclude (f b h l : Prop) (x : questions «rav-ashi» f b h l) : ¬b ∧ ¬l ∧ h ∧ ¬(h ↔ l) := by
  unfold questions at *
  grind

theorem independent (b h l : Prop) : (questions «rav-ashi» True b h l ∧ questions «rav-ashi» False b h l) ↔ ¬b ∧ h ∧ ¬l := by
  unfold questions at *
  grind

end Talmud.LevirExclusion
