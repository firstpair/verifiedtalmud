import VerifiedTalmud.Catalog

namespace Talmud.MerchantWindows
open Catalog

/- SOURCE: Bava Metzia 49b:5–6.
MODELING: For one sela compare the exact threshold cases and the stated return windows, without extrapolating to amounts above either threshold. -/

def ordinary (amount : Nat) (time : Nat) (consult : Nat) := amount=4 ∧ time≤consult

def lod (p : Person) (amount : Nat) (time : Nat) (day : Nat) := p=«rabbi-tarfon» ∧ amount=8 ∧ time≤day

theorem noCommonThreshold (amount : Nat) (time : Nat) (consult : Nat) (day : Nat) : lod «rabbi-tarfon» amount time day → ¬ordinary amount time consult := by
  unfold ordinary lod at *
  grind

theorem laterOpportunity (consult : Nat) (day : Nat) : (∃ t : Nat, consult<t ∧ lod «rabbi-tarfon» 8 t day) ↔ consult<day := by
  constructor
  · rintro ⟨t,h,k⟩; unfold lod at k; omega
  · exact fun h => ⟨day,h,rfl,rfl,Nat.le_refl _⟩

end Talmud.MerchantWindows
