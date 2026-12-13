import VerifiedTalmud.Catalog

namespace Talmud.IndigentBorrower
open Catalog

/- SOURCE: Bava Metzia 75b:8.
MODELING: Dimi’s warning concerns a known inability to pay and passing before the debtor. Hold indebtedness fixed. This is only the stated ground. -/

def concern (p : Person) (unable : Prop) (aware : Prop) (passes : Prop) := p=«rav-dimi» ∧ (unable ∧ aware ∧ passes)

theorem criterion (unable : Prop) (aware : Prop) (passes : Prop) : concern «rav-dimi» unable True passes ∧ ¬concern «rav-dimi» unable aware passes ↔ unable ∧ ¬aware ∧ passes := by
  unfold concern at *
  grind

theorem consequence (unable : Prop) (aware : Prop) (passes : Prop) (h : unable ∧ passes) : ¬concern «rav-dimi» unable aware passes ↔ ¬aware := by
  unfold concern at *
  grind

end Talmud.IndigentBorrower
