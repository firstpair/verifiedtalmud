import VerifiedTalmud.Catalog

namespace Talmud.DualSignatures
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:4:1.
MODELING: Both identify their own signatures. Represent mutual identification as a pair and an added witness as supplying the missing authentication. Do not extrapolate to a case of only one cross-identification. -/

def supported (p : Person) (crossed extra : Prop) :=
  p = rabi ∧ (crossed ∨ extra)
def people (extra : Bool) := 2 + extra.toNat

theorem necessary (m : Prop) :
    (∀ e, supported rabi m e → e) ↔ ¬m := by
  constructor
  · exact fun h k => h False ⟨rfl,.inl k⟩
  · unfold supported
    grind

theorem minimal (m : Prop) (limit : Nat) :
    (∃ e : Bool, supported rabi m (e = true) ∧ people e ≤ limit)
    ↔ 2 ≤ limit ∧ (m ∨ 3 ≤ limit) := by
  constructor
  · rintro ⟨e,a,b⟩
    cases e <;> simp [supported,people] at * <;> grind
  · rintro ⟨b,m|k⟩
    · exact ⟨false,⟨rfl,.inl m⟩,b⟩
    · exact ⟨true,⟨rfl,.inr rfl⟩,k⟩

theorem noCount :
    ¬∃ f : Nat → Prop, ∀ m, f (people false) ↔ supported rabi m False := by
  rintro ⟨f,h⟩
  have a := h True
  have b := h False
  simp [supported] at a b
  contradiction

end Talmud.DualSignatures
