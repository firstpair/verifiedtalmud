import VerifiedTalmud.Catalog

namespace Talmud.MixedBakedOffering
open Catalog

/- SOURCE: Menachot 63b:2.
MODELING: Represent the three compositions actually listed. Use the English gloss of ten total items without claiming that the paragraph's examples prove other proportions forbidden. -/

def listed (loaves : Nat) (wafers : Nat) := loaves+wafers=10 ∧ (loaves=0 ∨ wafers=0 ∨ loaves=wafers)

theorem uniqueMixedExample (loaves : Nat) (wafers : Nat) : listed loaves wafers → 0<loaves → 0<wafers → loaves=5 ∧ wafers=5 := by
  unfold listed at *
  grind

theorem noInferenceFromASingleType  : listed 10 0 ∧ listed 5 5 ∧ ∀ n m : Nat, listed n m → 0<n → n=10 ∨ n=5 := by
  unfold listed at *
  grind

end Talmud.MixedBakedOffering
