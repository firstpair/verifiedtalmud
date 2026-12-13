import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 33b:2-3. Rabbi Yoḥanan advises separate portions below an egg. The Gemara allows exactly one egg after the fact.
MODEL: Use hundredths of an egg for the volume. The after-the-fact test is restricted to the cited boundary and below.
-/
namespace Talmud.GrapeBatch
open Catalog

def test (v : Person) (start : Nat) := v=«rabbi-yochanan-b-napacha» ∧ start<100

theorem margin (x : Nat) :
    test «rabbi-yochanan-b-napacha» x ↔ ∀ extra : Nat, extra≤1 → x+extra≤100 := by
  constructor
  · intro k y h; unfold test at k; omega
  · intro h; have p:=h 1 (by decide); exact ⟨rfl,by omega⟩

theorem split (t : Nat) :
    (∃ x y, x+y=t ∧ test «rabbi-yochanan-b-napacha» x ∧ test «rabbi-yochanan-b-napacha» y) ↔ t≤198 := by
  constructor
  · rintro ⟨x,y,h,k,p⟩; unfold test at *; omega
  · intro h; exact ⟨min 99 t,t-99,by omega,by simp [test]; omega⟩

theorem residue (x drop : Nat) (h : x≤100) (k : 0<drop) :
    test «rabbi-yochanan-b-napacha» (x-drop) ∧ (¬test «rabbi-yochanan-b-napacha» x ↔ x=100) := by
  simp [test] at * <;> omega

end Talmud.GrapeBatch
