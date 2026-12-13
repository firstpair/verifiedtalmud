import VerifiedTalmud.Catalog

namespace Talmud.AdmissionTrial
open Catalog
set_option autoImplicit false

/-! DISPUTE candidates other than an already seated elder.
Count qualified members present for an explicit declaration. -/
def meets (view : Option Person) (scholar : Prop) (panel : Nat) :=
  3 ≤ panel ∨ view = some «abba-shaul» ∧ scholar

theorem exact_gap (s : Prop) (n : Nat) :
    (meets (some «abba-shaul») s n ∧ ¬meets none s n) ↔ s ∧ n < 3 := by
  simp [meets]
  grind

theorem improvement (s : Prop) (n extra : Nat) :
    (¬meets (some «abba-shaul») s n ∧ meets (some «abba-shaul») s (n+extra)) ↔
      ¬s ∧ n < 3 ∧ 3-n ≤ extra := by
  unfold meets
  grind

theorem uniform (n : Nat) :
    (∀ s, meets (some «abba-shaul») s n ↔ meets none s n) ↔ 3 ≤ n := by
  simp [meets]
  exact ⟨fun h => h True trivial,fun h _ _ => h⟩

end Talmud.AdmissionTrial
