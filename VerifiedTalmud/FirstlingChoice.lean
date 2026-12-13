import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 11:3:3-5. Yoḥanan’s answer to the coin objection makes the grandson one of two original recipients.
MODEL: Test only how consolidation changes allocation. Treat quantities as shares of a whole and set aside the separate appearance objection.
-/
namespace Talmud.FirstlingChoice
open Catalog

def consolidation (v : Person) (original other whole : Nat) :=
  v=«rabbi-yochanan-b-napacha» ∧ 0<original ∧ 0<other ∧ whole=original+other

theorem range (n gain : Nat) :
    (∃ a b, consolidation «rabbi-yochanan-b-napacha» a b n ∧ n-a=gain) ↔ 0<gain ∧ gain<n := by
  constructor
  · rintro ⟨a,b,h,k⟩; unfold consolidation at h; omega
  · intro h; exact ⟨n-gain,gain,by simp [consolidation]; omega⟩

theorem balance (a b n : Nat) (h : consolidation «rabbi-yochanan-b-napacha» a b n) :
    n-a=b ∧ (2*a=n ↔ a=b) := by
  unfold consolidation at h; omega

end Talmud.FirstlingChoice
