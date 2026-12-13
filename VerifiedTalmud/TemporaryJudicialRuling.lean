import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 12b:6-7. An elder reports Rabbi Yoḥanan’s leading case of rejection affecting the offering itself after a judicial reversal.
MODEL: Test a nonempty interval of judicial permission after designation as a historical ground of rejection. Avoid inferring the same from personal disability.
-/
namespace Talmud.TemporaryJudicialRuling
open Catalog

def test (v : Person) (designation ruling reversal : Nat) := v=«rabbi-yochanan-b-napacha» ∧ designation<ruling ∧ ruling<reversal

theorem criterion (d r : Nat) :
    (∃ t, test «rabbi-yochanan-b-napacha» d t r) ↔ d+2≤r := by
  constructor
  · rintro ⟨t,_,x,y⟩
    omega
  · intro h
    exact ⟨d+1,rfl,by omega⟩

theorem boundary (d t r k : Nat) (h : test «rabbi-yochanan-b-napacha» d t r) :
    test «rabbi-yochanan-b-napacha» d (t+k) r ↔ k<r-t := by
  simp [test] at * <;> grind

end Talmud.TemporaryJudicialRuling
