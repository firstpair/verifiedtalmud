import VerifiedTalmud.Catalog
/-! 48b:3–5. ACCOUNTING In the proposed explanation count only inherited money toward each brother’s ten dinars. -/
namespace Talmud.InheritedDinars
open Catalog

def sufficient (p : Person) (x y : Nat) := p = «rabbi-yehudah-b-ilai» ∧ 10 ≤ x ∧ 10 ≤ y

theorem minimal (x y : Nat) (h : x+y = 5*4) :
    sufficient «rabbi-yehudah-b-ilai» x y ↔ x = 10 ∧ y = 10 := by simp [sufficient]; omega

theorem shift (x y : Nat) (h : x < 10) :
    (∃ n, n ≤ y ∧ sufficient «rabbi-yehudah-b-ilai» (x+n) (y-n)) ↔ 20 ≤ x+y := by
  constructor
  · rintro ⟨n,k,u⟩; unfold sufficient at u; omega
  · intro s; exact ⟨10-x,by omega,rfl,by omega,by omega⟩

end Talmud.InheritedDinars
