import VerifiedTalmud.Catalog
/-! 5:2:2. Isolate Judah’s day-for-day test before the discussion of shorter periods. -/
namespace Talmud.MinimumReturnDays
open Catalog

def hearing (p : Person) (lapsed observed : Nat) : Prop := p = «rabbi-yehudah-b-ilai» ∧ lapsed ≤ observed
theorem earliest (l o : Nat) :
    (hearing «rabbi-yehudah-b-ilai» l o ∧ ∀ k < o, ¬ hearing «rabbi-yehudah-b-ilai» l k) ↔ o = l := by
  simp [hearing]; constructor
  · rintro ⟨h,g⟩; have := g l; omega
  · rintro rfl; exact ⟨Nat.le_refl _,fun _ k => k⟩
theorem together (a b c d : Nat) (h : hearing «rabbi-yehudah-b-ilai» a c) (k : hearing «rabbi-yehudah-b-ilai» b d) :
    hearing «rabbi-yehudah-b-ilai» (a+b) (c+d) := by simp [hearing] at *; omega

end Talmud.MinimumReturnDays
