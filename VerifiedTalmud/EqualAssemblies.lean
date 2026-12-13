import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 79a:21-23. Rav counts an exact half as a majority for each group. Rav Kahana rejects the tie, with variant accounts of its consequences.
MODEL: Compare inclusive and strict majorities only. Assume two nonempty groups partition the public.
-/
namespace Talmud.EqualAssemblies
open Catalog

def test (v : Person) (a b : Nat) := v=«rav» ∧ 0<a ∧ 0<b ∧ a+b≤2*a

theorem joint (a b : Nat) :
    (test «rav» a b ∧ test «rav» b a) ↔ 0<a ∧ a=b := by
  simp [test] at * <;> omega

theorem parity (t : Nat) :
    (∃ a b, a+b=t ∧ test «rav» a b ∧ test «rav» b a) ↔ 0<t ∧ t%2=0 := by
  constructor
  · rintro ⟨a,b,h,p⟩; rw [joint] at p; omega
  · intro h; exact ⟨t/2,t/2,by omega,(joint _ _).mpr ⟨by omega,rfl⟩⟩

theorem movement (a b k : Nat) (h : test «rav» a b) (p : test «rav» b a) (x : 0<k) (y : k<a) :
    ¬test «rav» (a-k) (b+k) ∧ test «rav» (b+k) (a-k) ∧ (b+k)-(a-k)=2*k := by
  simp [test] at * <;> omega

end Talmud.EqualAssemblies
