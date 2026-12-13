import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 7:2:3. Rabbi Yose ben Abun locates consecration at departure from the cup.
MODEL: Order advance declaration, exit and consumption. Require effect no earlier than exit and no later than consumption to test the competing timing objections.
-/
namespace Talmud.CupDesignationTiming
open Catalog

def test (v : Person) (a e x c : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (a≤x ∧ x≤e ∧ e≤c)

theorem criterion (a x e c : Nat) (h : test «rebbi-yose-b-rebbu-abun» a e x c) :
    (e≠x → x<c) ∧ (c=x → e=x) := by
  simp [test] at * <;> grind

theorem boundary (a x c : Nat) :
    (∃ e, test «rebbi-yose-b-rebbu-abun» a e x c) ↔ a≤x ∧ x≤c := by
  constructor
  · rintro ⟨e,h⟩
    simp [test] at h
    omega
  · rintro ⟨q,h⟩
    exact ⟨x,rfl,q,Nat.le_refl _,h⟩

end Talmud.CupDesignationTiming
