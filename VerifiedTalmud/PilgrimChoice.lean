import VerifiedTalmud.Catalog
/-! 4:7:2. Distinguish removing Jeroboam’s roadblocks from requiring everyone to ascend. The model compares the two formulations in the reply. It makes no claim about the historical number of pilgrims. -/
namespace Talmud.PilgrimChoice
open Catalog

def meets {α : Type} (king : Person) (willing goes : α → Prop) :=
  king = «hosea-the-son-of-elah» ∧ ∀ x, willing x → goes x
theorem required {α : Type} (w : α → Prop) :
    (∀ g, meets «hosea-the-son-of-elah» w g → ∀ x, g x) ↔ ∀ x, w x :=
  ⟨fun h => h w ⟨rfl,fun _ => id⟩,fun h _ m x => m.2 x (h x)⟩
theorem distinction : ∃ w g : Bool → Prop, meets «hosea-the-son-of-elah» w g ∧ (∃ x, g x) ∧ ¬∀ x, g x :=
  ⟨fun x => x = true,fun x => x = true,⟨rfl,fun _ => id⟩,⟨true,rfl⟩,fun h => Bool.noConfusion (h false)⟩
theorem combine {α : Type} (a b g : α → Prop) :
    meets «hosea-the-son-of-elah» (fun x => a x ∨ b x) g ↔ meets «hosea-the-son-of-elah» a g ∧ meets «hosea-the-son-of-elah» b g := by
  exact ⟨fun h => ⟨⟨rfl,fun x u => h.2 x (.inl u)⟩,⟨rfl,fun x u => h.2 x (.inr u)⟩⟩,
    fun ⟨h,k⟩ => ⟨rfl,fun x u => u.elim (h.2 x) (k.2 x)⟩⟩

end Talmud.PilgrimChoice
