import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 74b:2. Rav Menashe assigns wood chips to grinding. Rav Ashi adds cutting when measurements matter.
MODEL: distinguish grounds, not the number of offerings. Aggregate independent batches.
-/
namespace Talmud.MeasuredChips
open Catalog

def grounds (v : Person) (batches measured count : Nat) :=
  measured ≤ batches ∧
  ((v = «rav-menashe» ∧ count=batches) ∨
   (v = «rav-ashi» ∧ count=measured))

theorem recover (b m g c n : Nat) (a : grounds «rav-menashe» b m g)
    (k : grounds «rav-ashi» b m c) (t : g+c=n) :
    n-b=m ∧ 2*b-n=b-m ∧ (n=2*b ↔ m=b) := by
  simp [grounds,«rav-menashe»,«rav-ashi»] at *
  omega

theorem spectrum (b n : Nat) :
    (∃ m g c, grounds «rav-menashe» b m g ∧ grounds «rav-ashi» b m c ∧ g+c=n) ↔
      b ≤ n ∧ n ≤ 2*b := by
  constructor
  · rintro ⟨m,g,c,h,k,t⟩
    simp [grounds,«rav-menashe»,«rav-ashi»] at *
    omega
  · intro h
    exact ⟨n-b,b,n-b,⟨by omega,Or.inl ⟨rfl,rfl⟩⟩,⟨by omega,Or.inr ⟨rfl,rfl⟩⟩,by omega⟩

end Talmud.MeasuredChips
