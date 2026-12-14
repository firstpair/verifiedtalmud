import VerifiedTalmud.Catalog

namespace Talmud.DividedProperty
open Catalog

/- SOURCE: Yevamot 39a:3–4.
MODELING: Model Rava’s reconstruction for Beit Shammai on property arising while awaiting levirate marriage. Assume equal division after maamar and all to her side otherwise, with indivisible units. -/

def split (p : Person) (total : Nat) (woman : Nat) (heirs : Nat) (betrothed : Prop) := p=rava ∧ total=woman+heirs ∧ (betrothed → woman=heirs) ∧ (¬betrothed → heirs=0)

theorem recoveringStatus (total : Nat) (woman : Nat) (heirs : Nat) (betrothed : Prop) : split rava total woman heirs betrothed → 0<total → (0<heirs ↔ betrothed) := by
  unfold split at *
  grind

theorem divisibility (total : Nat) (woman : Nat) (heirs : Nat) (betrothed : Prop) : split rava total woman heirs betrothed → ∀ k : Nat, total=2*k+1 → ¬betrothed ∧ woman=total := by
  unfold split
  rintro ⟨_,ht,h,n⟩ k hk
  by_cases b : betrothed
  · have e := h b; omega
  · have e := n b; exact ⟨b,by omega⟩

end Talmud.DividedProperty
