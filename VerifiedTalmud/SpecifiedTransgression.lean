import VerifiedTalmud.Catalog

namespace Talmud.SpecifiedTransgression
open Catalog

/- SOURCE: Zevachim 39b:1–2.
MODELING: The baraita selects offerings atoning for a specified transgression over festival and New Moon offerings. Partition a total among just these three classes and record the excluded count. -/

def specifiedTransgression (specific : Nat) (festival : Nat) (moon : Nat) (omitted : Nat) (total : Nat) := omitted=festival+moon ∧ total=specific+festival+moon

theorem criterion (specific : Nat) (festival : Nat) (moon : Nat) (omitted : Nat) (total : Nat) (h : specifiedTransgression specific festival moon omitted total) : total-omitted=specific := by
  unfold specifiedTransgression at *
  grind

theorem consequence (specific : Nat) (festival : Nat) (moon : Nat) (omitted : Nat) (total : Nat) (h : specifiedTransgression specific festival moon omitted total) : total=specific ↔ festival=0 ∧ moon=0 := by
  unfold specifiedTransgression at *
  grind

end Talmud.SpecifiedTransgression
