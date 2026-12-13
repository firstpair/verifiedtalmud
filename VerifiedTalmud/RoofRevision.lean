import VerifiedTalmud.Catalog

namespace Talmud.RoofRevision
open Catalog
set_option autoImplicit false

/-! Interventions for an existing uncoated roof. Do not equate
the later unattributed sentence with any named speaker. -/
inductive Report where | hillel | shammai | meir
def authority : Report → Person
  | .meir => «rabbi-meir»
  | _ => «rabbi-yehudah-b-ilai»

def ready (r : Report) (move lift : Prop) :=
  match r with
  | .hillel => move ∨ lift
  | .shammai => move ∧ lift
  | .meir => lift

theorem nested (m l : Prop) :
    (ready .shammai m l → ready .meir m l) ∧
    (ready .meir m l → ready .hillel m l) := ⟨And.right, Or.inr⟩

theorem judgment (r : Report) :
    ready r False True ∧ ¬ ready r True False ↔ authority r = «rabbi-meir» := by
  cases r <;> simp [ready,authority] <;> decide

theorem school_needed (m l : Prop) :
    (∀ r s, authority r = «rabbi-yehudah-b-ilai» →
     authority s = «rabbi-yehudah-b-ilai» → (ready r m l ↔ ready s m l)) ↔
    (m ↔ l) := by
  constructor
  · intro h
    have t := h .hillel .shammai rfl rfl
    simp [ready] at t
    grind
  · intro h r s _ _
    cases r <;> cases s <;> simp [ready,h]

theorem compatible (r : Report) :
    (∀ m l : Prop, m → ready r m l) ↔ r = .hillel := by
  constructor
  · intro h
    have k := h True False trivial
    cases r <;> simp [ready] at *
  · rintro rfl m l hm
    exact Or.inl hm

theorem reverse_not_forced :
    ∃ f : Prop → Prop → Prop, (∀ m l, m → f m l) ∧ ¬f False True :=
  ⟨fun m _ => m,fun _ _ h => h,id⟩

end Talmud.RoofRevision
