import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 3a:15. Hisda's calendar distinction at 3a:14 invokes the twentieth year noted in Kislev and again in Nisan.
MODEL: a fixed non-leap cycle indexed from Nisan as 1. Assume the second observation is the next Nisan and both date the same reign. The latter assumption is challenged in 3a:16.
-/
namespace Talmud.KislevBoundary
open Catalog

def reports (writer : Person) (a b : Nat) :=
  writer = «nehemiah» ∧ a=20 ∧ b=20
def crosses (start : Nat) := 9 < start ∨ start=1
def fits (writer : Person) (start : Nat) :=
  ∃ a b, reports writer a b ∧ ((crosses start ∧ b=a+1) ∨ (¬crosses start ∧ b=a))

def policy (v : Person) (israel : Prop) (m : Nat) :=
  v = «rav-chisda» ∧ ((israel ∧ m=1) ∨ (¬israel ∧ m=7))

theorem excludedArc (m : Nat) (pos : 1 ≤ m) :
    fits «nehemiah» m ↔ 2 ≤ m ∧ m ≤ 9 := by
  constructor
  · rintro ⟨a,b,⟨_,ha,hb⟩,r⟩
    unfold crosses at r
    omega
  · intro h
    exact ⟨20,20,⟨rfl,rfl,rfl⟩,Or.inr ⟨by unfold crosses; omega,rfl⟩⟩

theorem choose (i : Prop) (m : Nat) (p : policy «rav-chisda» i m) :
    fits «nehemiah» m ↔ ¬i := by
  unfold policy at p
  have h := excludedArc m (by omega)
  rw [h]
  grind

theorem weakerThanPolicy :
    ∃ m, fits «nehemiah» m ∧ ¬∃ i, policy «rav-chisda» i m := by
  exact ⟨5,by simp [fits,reports,crosses,policy]⟩

end Talmud.KislevBoundary
