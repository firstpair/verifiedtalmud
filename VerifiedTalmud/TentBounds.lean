import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:1:13. Rav's tent-city rule, and the proposed answer that
Moses provided three huts and three barns. Ignore the separate accounts
based on the character of the encampment.
MODEL: one ray, with the destination beyond the outer tent. Test only
the two configurations explicitly compared, not lesser building counts.
-/

namespace Talmud.TentBounds
open Catalog

inductive Camp where | tents | equipped
open Camp

def reaches (authority : Person) (kind : Camp) (tent edge limit point : Nat) :=
  authority = «rav» ∧ point ≤
    (match kind with | tents => tent | equipped => edge) + limit

def answer (builder : Person) (kind : Camp) :=
  builder = «moses» ∧ kind = equipped

theorem gain (t e l p : Nat) :
    (reaches «rav» equipped t e l p ∧ ¬reaches «rav» tents t e l p) ↔
      t + l < p ∧ p ≤ e+l := by
  simp [reaches]
  grind

theorem allResidents (e l p : Nat) :
    (∀ t, t ≤ e → reaches «rav» tents t e l p) ↔ p ≤ l := by
  constructor
  · intro h
    simpa [reaches] using h 0 (Nat.zero_le _)
  · intro h t _
    simp [reaches]
    omega

theorem studyReach (kind : Camp) (e l offset : Nat) (built : answer «moses» kind) :
    (∀ t, t ≤ e → reaches «rav» kind t e l (e+offset)) ↔ offset ≤ l := by
  rw [built.2]
  constructor
  · intro h
    simpa [reaches] using h 0 (Nat.zero_le _)
  · intro h t _
    simp [reaches,h]

theorem newCommonDestination (kind : Camp) (e l : Nat) (built : answer «moses» kind) :
    (∃ d, 0 < d ∧ (∀ t, t ≤ e → reaches «rav» kind t e l (e+d)) ∧
      ¬(∀ t, t ≤ e → reaches «rav» tents t e l (e+d))) ↔
      0 < e ∧ 0 < l := by
  simp only [studyReach kind e l _ built, allResidents]
  constructor
  · rintro ⟨d,_,_,_⟩
    omega
  · intro h
    exact ⟨l,by omega,by omega,by omega⟩

end Talmud.TentBounds
