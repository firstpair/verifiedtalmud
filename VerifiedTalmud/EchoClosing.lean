import VerifiedTalmud.Catalog

namespace Talmud.EchoClosing
open Catalog
set_option autoImplicit false

/- Topics are abstract identifiers. Treat an echo as carrying a
   single topic, ignoring possible compound formulas. -/
def closing (authority : Person) (finalTopic echo : Nat) :=
  authority = «shmuel-(amora)» ∧ echo = finalTopic

theorem agreement (initial finalTopic : Nat) :
    (∃ e, closing «shmuel-(amora)» finalTopic e ∧ e = initial) ↔ initial = finalTopic := by
  simp [closing]
  exact eq_comm

theorem separate (initial finalTopic : Nat) (h : initial ≠ finalTopic) :
    (∃ e, closing «shmuel-(amora)» finalTopic e ∧ e ≠ initial) ∧
      (∃ e, e = initial ∧ ¬closing «shmuel-(amora)» finalTopic e) :=
  ⟨⟨finalTopic,⟨rfl,rfl⟩,Ne.symm h⟩,⟨initial,rfl,fun k => h k.2⟩⟩

theorem count (raw counted : Nat) (h : raw = counted+1) :
    (3 ≤ counted ∧ counted ≤ 7) ↔ (4 ≤ raw ∧ raw ≤ 8) := by omega

end Talmud.EchoClosing
