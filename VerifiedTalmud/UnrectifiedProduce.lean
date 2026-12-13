import VerifiedTalmud.Catalog

namespace Talmud.UnrectifiedProduce
open Catalog

/- SOURCE: Yevamot 89a:6–8.
MODELING: Ḥisda explains deliberate separation from impure produce for pure as a complete failure. The competing reading preserves the separated part but not the balance. Compare quantities still requiring correction. -/

def unrectifiedProduce (p : Person) (part : Nat) (balance : Nat) (remaining : Nat) := p=«rav-chisda» ∧ (remaining=part+balance)

theorem criterion (part : Nat) (balance : Nat) (remaining : Nat) (h : unrectifiedProduce «rav-chisda» part balance remaining) : remaining-balance=part := by
  unfold unrectifiedProduce at *
  grind

theorem consequence (part : Nat) (balance : Nat) (remaining : Nat) (h : unrectifiedProduce «rav-chisda» part balance remaining) : balance<remaining ↔ 0<part := by
  unfold unrectifiedProduce at *
  grind

end Talmud.UnrectifiedProduce
