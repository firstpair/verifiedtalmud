import VerifiedTalmud.Catalog

namespace Talmud.DividedMourning
open Catalog
set_option autoImplicit false

/-! SOURCE Rabbi Mani's composite instruction.
MODEL one uniform switch as an attempted simplification only. -/
def instruction (recipient : Person) (tear mourn defile : Prop) :=
  recipient = «rebbi-la-from-kufra» ∧ tear ∧ mourn ∧ ¬defile

theorem no_single_switch (a b c : Prop) (h : instruction «rebbi-la-from-kufra» a b c) :
    ¬∃ x : Prop, (a ↔ x) ∧ (b ↔ x) ∧ (c ↔ x) := by
  unfold instruction at h
  grind

theorem exceptions (a b c : Prop) :
    instruction «rebbi-la-from-kufra» a b c ↔ ¬(a → c) ∧ ¬(b → c) := by
  simp [instruction]
  grind

theorem insufficient_mourning :
    ∃ a b c, a ∧ b ∧ ¬instruction «rebbi-la-from-kufra» a b c ∧
      instruction «rebbi-la-from-kufra» a b (¬c) := by
  exact ⟨True,True,True,by simp [instruction]⟩

end Talmud.DividedMourning
