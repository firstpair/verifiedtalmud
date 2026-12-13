import VerifiedTalmud.Catalog

namespace Talmud.TenBakedUnits
open Catalog

/- SOURCE: Menachot 72b:21–22.
MODELING: For an oven offering of ten pieces contrast uniformity in Rav Pappa's reading with Rabbi Shimon's additional equal split. Do not extend this split to arbitrary mixtures. -/

def uniform (p : Person) (loaves : Nat) (wafers : Nat) := p=«rav-pappa» ∧ loaves+wafers=10 ∧ (loaves=0 ∨ wafers=0)

def splitAllowed (p : Person) (loaves : Nat) (wafers : Nat) := p=«shimon-bar-yochai» ∧ loaves+wafers=10 ∧ (loaves=0 ∨ wafers=0 ∨ loaves=wafers)

theorem uniqueMixture (loaves : Nat) (wafers : Nat) : splitAllowed «shimon-bar-yochai» loaves wafers ∧ ¬uniform «rav-pappa» loaves wafers ↔ loaves=5 ∧ wafers=5 := by
  unfold uniform splitAllowed at *
  grind

theorem singleReplacement (loaves : Nat) (wafers : Nat) : splitAllowed «shimon-bar-yochai» loaves wafers → 0<loaves → ¬splitAllowed «shimon-bar-yochai» (loaves-1) (wafers+1) := by
  unfold splitAllowed at *
  grind

end Talmud.TenBakedUnits
