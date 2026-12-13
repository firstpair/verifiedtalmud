import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 11a:12. The report concerning Onkelos is reread as permitted goods valued at seventy Tyrian maneh rather than currency itself.
MODEL: Divide the goods into bed and utensils, taking the reported total as exact.
-/
namespace Talmud.MemorialValue
open Catalog

def test (v : Person) (bed utensils : Nat) := v=«onkelos» ∧ bed+utensils=70

theorem range (b : Nat) :
    (∃ u, test «onkelos» b u) ↔ b≤70 := by
  constructor
  · rintro ⟨u,p⟩; simp [test] at p; omega
  · intro h; exact ⟨70-b,by simp [test]; omega⟩

theorem exchange (a b c d : Nat) (h : test «onkelos» a b) (k : test «onkelos» c d) :
    a-c=d-b := by
  simp [test] at * <;> omega

end Talmud.MemorialValue
