import VerifiedTalmud.Catalog

namespace Talmud.FirstShofar
open Catalog

/- SOURCE: Bava Kamma 37b:9–10.
MODELING: Compare the threshold of three successive qualifying incidents with the rejected suggestion to discount the first. No subsequent reversion modeled. -/

def counted (p : Person) (count : Nat) := p=rava ∧ 3≤count

def discount (count : Nat) := 3≤count-1

theorem uniqueSeparation (count : Nat) : ¬(counted rava count ↔ discount count) ↔ count=3 := by
  unfold counted discount at *
  grind

theorem oneExtraEvent (count : Nat) : counted rava count ↔ discount (count+1) := by
  unfold counted discount at *
  grind

end Talmud.FirstShofar
