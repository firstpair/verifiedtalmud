import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 51b:7-8. Rava leaves open whether undoing the last addition restores the earlier responsibility or leaves the later party responsible.
MODEL: In the restored nine-handbreadth case allocate one fixed obligation in whole units exclusively to one of the parties. Do not decide the dilemma.
-/
namespace Talmud.RestoredPitAttribution
open Catalog

def test (v : Person) (persists : Prop) (obligation earlier later : Nat) := v=«rava» ∧ (persists ∧ earlier=0 ∧ later=obligation ∨ ¬persists ∧ earlier=obligation ∧ later=0)

theorem criterion (o e l : Nat) :
    (∃ p : Prop, test «rava» p o e l) ↔ e+l=o ∧ (e=0 ∨ l=0) := by
  constructor
  · rintro ⟨p,h⟩
    simp [test] at h <;> grind
  · rintro ⟨h,k⟩
    exact ⟨e=0,by simp [test] <;> grind⟩

theorem boundary (o e l : Nat) :
    test «rava» False o e l ∧ test «rava» True o e l ↔ o=0 ∧ e=0 ∧ l=0 := by
  simp [test] at * <;> grind

end Talmud.RestoredPitAttribution
