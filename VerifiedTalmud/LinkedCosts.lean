import VerifiedTalmud.Catalog

namespace Talmud.LinkedCosts
open Catalog

/- SOURCE: Bava Kamma 85a:9–10.
MODELING: For the stated complication Judah assigns medical cost but excludes lost time. Compare the Sages’ linking of the two duties. Use positive amounts for observable payments. -/

def diverges (p : Person) (care : Nat) (lost : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (care≠care+lost)

theorem criterion (care : Nat) (lost : Nat) : diverges «rabbi-yehudah-b-ilai» care lost ↔ 0<lost := by
  unfold diverges at *
  grind

theorem consequence (care : Nat) (lost : Nat) (k : Nat) : diverges «rabbi-yehudah-b-ilai» (care+k) lost ↔ diverges «rabbi-yehudah-b-ilai» care lost := by
  unfold diverges at *
  grind

end Talmud.LinkedCosts
