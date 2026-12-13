import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 45a:8. Rav Yosef reasons from the court outside its chamber. Abaye supplies another purpose. Compare 45a:5–9.
MODEL: All 71 outside, at least 23 retained for an optional departure. Consider the two named collective purposes only.
-/
namespace Talmud.CompleteDeparture
open Catalog

def canExplain (report : Person) (measurement expansion : Prop) :=
  measurement ∨ (report = «abaye» ∧ expansion)

theorem maximum (n : Nat) :
    (23 ≤ 71-n) ↔ n ≤ 48 := by omega

theorem countermodel (m e : Prop) :
    (canExplain «abaye» m e ∧ ¬ canExplain «rav-yosef-b-chiyya» m e) ↔ ¬ m ∧ e := by
  simp [canExplain, «abaye», «rav-yosef-b-chiyya»]; grind

theorem necessary (e : Prop) :
    (∀ m, canExplain «abaye» m e → m) ↔ ¬ e := by
  constructor
  · intro h he; exact h False (Or.inr ⟨rfl,he⟩)
  · intro h m hm; exact hm.resolve_right (fun q => h q.2)

end Talmud.CompleteDeparture
