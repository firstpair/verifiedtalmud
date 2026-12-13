import VerifiedTalmud.Catalog
/-! 3:8:4. Berekhyah’s objection relies on a square measure. Distinguish the existence of a square standard from the natural shape of an organism. Linear dimensions are in abstract hair-widths. -/
namespace Talmud.SquareMeasure
open Catalog

def measure (p : Person) (w h : Nat) := p = «rabbi-berekhyah» ∧ w*h = 9*4
theorem side (n : Nat) : measure «rabbi-berekhyah» n n ↔ n = 6 := by
  constructor
  · intro h
    have e := h.2
    by_cases b : n < 6
    · have := Nat.mul_le_mul (show n ≤ 5 by omega) (show n ≤ 5 by omega); omega
    · by_cases c : n = 6
      · exact c
      · have := Nat.mul_le_mul (show 7 ≤ n by omega) (show 7 ≤ n by omega); omega
  · rintro rfl; exact ⟨rfl,rfl⟩
theorem shape : ∃ a b, measure «rabbi-berekhyah» a b ∧ a ≠ b := ⟨4,9,⟨rfl,rfl⟩,by decide⟩
def denies (p : Person) (natural : Nat → Nat → Prop) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧ ∀ n, ¬natural n n
theorem reconcile : ∃ natural, denies «rabban-shimon-b-gamliel-(ii)» natural ∧ measure «rabbi-berekhyah» 6 6 ∧ natural 4 9 :=
  ⟨fun a b => a ≠ b,⟨rfl,fun _ h => h rfl⟩,(side 6).mpr rfl,by decide⟩

end Talmud.SquareMeasure
