import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 4a:3. Rav Yitzḥak son of Rav Idi is an alternative transmitter to Rav Yitzḥak bar Adda for the lyre verse.
MODEL: Use the alternate attribution conditionally. The translation supplies a waking lyre, study and dawn. Require a positive study interval without deriving midnight from the verse.
-/
namespace Talmud.LyreBeforeDawn
open Catalog

def test (v : Person) (wake dawn study : Nat) := v=«rav-yitzchak-b-rav-idi» ∧ study>0 ∧ wake+study=dawn

theorem criterion (w d : Nat) :
    (∃ s, test «rav-yitzchak-b-rav-idi» w d s) ↔ w<d := by
  constructor
  · rintro ⟨s,_,x,y⟩
    omega
  · intro h
    exact ⟨d-w,rfl,by omega⟩

theorem boundary (w d s : Nat) (h : test «rav-yitzchak-b-rav-idi» w d s) (k : 1<s) :
    test «rav-yitzchak-b-rav-idi» (w+1) d (s-1) ∧ w≠w+1 := by
  simp [test] at * <;> grind

end Talmud.LyreBeforeDawn
