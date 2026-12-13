import VerifiedTalmud.Catalog

namespace Talmud.NoShame
open Catalog
set_option autoImplicit false

def wish (speaker target : Person) (r : Person → Person → Prop) :=
  speaker = «rav» ∧ (∀ y, ¬ r target y) ∧ (∀ y, ¬ r y target)

theorem distinction :
    ∃ r : Person → Person → Prop, (∀ y, ¬ r y «shimon-b-chalafta») ∧
      ¬wish «rav» «shimon-b-chalafta» r := by
  have h : «shimon-b-chalafta» ≠ «rav» := by decide
  refine ⟨fun x y => x = «shimon-b-chalafta» ∧ y = «rav», ?_, ?_⟩
  · simp [h]
  · exact fun e => e.2.1 «rav» ⟨rfl,rfl⟩

theorem symmetry (r : Person → Person → Prop) (h : ∀ x y, r x y → r y x) :
    wish «rav» «shimon-b-chalafta» r ↔ ∀ y, ¬r y «shimon-b-chalafta» := by
  unfold wish
  grind

end Talmud.NoShame
