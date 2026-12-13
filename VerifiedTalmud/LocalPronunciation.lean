import VerifiedTalmud.Catalog

namespace Talmud.LocalPronunciation
open Catalog
set_option autoImplicit false

def distinguish (p : Person) (a b : Prop) := p=«rabbi-natan-habavli» ∧ (a ∧ ¬b)

theorem collapsed (a b : Prop) (x : distinguish «rabbi-natan-habavli» a b) : ¬(a ↔ b) ∧ ¬distinguish «rabbi-natan-habavli» b a := by
  unfold distinguish at *
  grind

theorem transmission (a b c : Prop) (x : distinguish «rabbi-natan-habavli» a b) : ((a ↔ c) ↔ ¬(b ↔ c)) ∧ ¬((a ↔ c) ∧ (b ↔ c)) := by
  unfold distinguish at *
  grind

end Talmud.LocalPronunciation
