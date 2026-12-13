import VerifiedTalmud.Catalog
/-! SOURCE Ketubot 39b:4. Abaye reads the fine as payable on non-marriage. MODELING Only the seduction case. The two immediate components are distinct from the contingent fine. -/
namespace Talmud.SeparatePayments
open Catalog

def bill (p : Person) (married : Prop) (shame loss fine now later : Nat) :=
  p = «abaye» ∧ now = shame + loss ∧ ((married ∧ later = 0) ∨ (¬married ∧ later = fine))
theorem recover (m : Prop) (a b f n l : Nat) (hf : 0 < f) (h : bill «abaye» m a b f n l) :
    (n+l = a+b ↔ m) ∧ (n+l = a+b+f ↔ ¬ m) := by
  rcases h with ⟨_,rfl,⟨hm,rfl⟩|⟨hm,rfl⟩⟩ <;> simp [hm] <;> omega
theorem shared (a b f x y u v : Nat) (h : bill «abaye» True a b f x y)
    (k : bill «abaye» False a b f u v) : x = u ∧ u+v = x+y+f := by
  simp [bill] at h k
  omega
theorem zeroModel (a b : Nat) : bill «abaye» True a b 0 (a+b) 0 ∧ bill «abaye» False a b 0 (a+b) 0 := by
  simp [bill]

end Talmud.SeparatePayments
