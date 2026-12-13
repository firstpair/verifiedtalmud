import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 62b:3-5. Rabbi Shimon lists three offerings, each requiring two of three rites.
MODEL: Count individual peace offerings, communal peace offerings and guilt offerings of the stated kind. Record hand placement and waving before and after slaughter.
-/
namespace Talmud.RitualIncidence
open Catalog

def test (v : Person) (i c g hands live after : Nat) := v=«shimon-bar-yochai» ∧ hands=i+g ∧ live=c+g ∧ after=i+c

theorem doubleCount (i c g h l a : Nat) (p : test «shimon-bar-yochai» i c g h l a) :
    h+l+a=2*(i+c+g) ∧ h+l-a=2*g ∧ h+a-l=2*i ∧ a+l-h=2*c := by
  simp [test] at * <;> omega

theorem feasible (h l a : Nat) :
    (∃ i c g, test «shimon-bar-yochai» i c g h l a) ↔ h≤l+a ∧ l≤h+a ∧ a≤h+l ∧ (h+l+a)%2=0 := by
  constructor
  · rintro ⟨i,c,g,p⟩; unfold test at p; omega
  · intro p; exact ⟨(h+a-l)/2,(l+a-h)/2,(h+l-a)/2,by simp [test]; omega⟩

theorem symmetry (i c g h l a : Nat) (p : test «shimon-bar-yochai» i c g h l a) :
    (h=l ∧ l=a) ↔ i=c ∧ c=g := by
  simp [test] at * <;> omega

end Talmud.RitualIncidence
