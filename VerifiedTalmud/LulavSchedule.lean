import VerifiedTalmud.Catalog
/-! 42a:7. Model Judah’s three operations on water for the lulav in increasing order. Assume permissions for lesser changes persist. This assumption is explicit and not needed for the parallel on children. -/
namespace Talmud.LulavSchedule
open Catalog

def permitted (p : Person) (day action : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ day ≤ 2 ∧ action ≤ day
theorem nested (d e : Nat) (hd : d ≤ 2) (he : e ≤ 2) :
    (∀ a, permitted «rabbi-yehudah-b-ilai» d a → permitted «rabbi-yehudah-b-ilai» e a) ↔ d ≤ e :=
  ⟨fun h => (h d ⟨rfl,hd,Nat.le_refl _⟩).2.2,fun u _ h => ⟨rfl,he,Nat.le_trans h.2.2 u⟩⟩
theorem distinguish (d e : Nat) (h : d < e) (he : e ≤ 2) :
    ∃ a, permitted «rabbi-yehudah-b-ilai» e a ∧ ¬permitted «rabbi-yehudah-b-ilai» d a :=
  ⟨e,⟨rfl,he,Nat.le_refl _⟩,fun k => (Nat.not_le_of_lt h) k.2.2⟩
theorem replacing (d : Nat) : permitted «rabbi-yehudah-b-ilai» d 2 ↔ d = 2 := by
  simp [permitted]; omega

end Talmud.LulavSchedule
