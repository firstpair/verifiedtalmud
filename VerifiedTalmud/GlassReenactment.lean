import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 8:11:5. The two Yoses and Shimon ben Shetach are credited with the glass decree. A proposed answer invokes forgotten practice and renewed agreement.
MODEL: Test a discrete chronology with a strict intermediate lapse. No dates inferred.
-/
namespace Talmud.GlassReenactment
open Catalog

def renewal (a b c : Person) (first last : Nat) :=
  a=«yose-b-yoezer» ∧ b=«yose-b-yochanan» ∧ c=«shimon-b-shetach» ∧
    ∃ t, first<t ∧ t<last

theorem possible (f l : Nat) :
    renewal «yose-b-yoezer» «yose-b-yochanan» «shimon-b-shetach» f l ↔ f+2≤l := by
  simp [renewal]
  constructor
  · rintro ⟨t,a,b⟩; omega
  · intro h; exact ⟨f+1,by omega,by omega⟩

theorem uniqueGap (f l : Nat)
    (h : renewal «yose-b-yoezer» «yose-b-yochanan» «shimon-b-shetach» f l) :
    (∀ i j, f<i → i<l → f<j → j<l → i=j) ↔ l=f+2 := by
  rw [possible] at h
  constructor
  · intro k; specialize k (f+1) (l-1); omega
  · intros; omega

end Talmud.GlassReenactment
