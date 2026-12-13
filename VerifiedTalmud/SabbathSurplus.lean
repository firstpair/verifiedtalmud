import VerifiedTalmud.Catalog

namespace Talmud.SabbathSurplus
open Catalog
set_option autoImplicit false

def concern (p : Person) (c s : Prop) := p=«rav-dimi-of-nehardea» ∧ c ∧ s

theorem combine (c s : Prop) : concern «rav-dimi-of-nehardea» c s ↔ concern «rav-dimi-of-nehardea» True s ∧ concern «rav-dimi-of-nehardea» c True := by
  unfold concern at *
  grind

theorem reject (c s : Prop) (a : c ∨ s) : ¬concern «rav-dimi-of-nehardea» c s ↔ ¬(c ↔ s) := by
  unfold concern at *
  grind

end Talmud.SabbathSurplus
