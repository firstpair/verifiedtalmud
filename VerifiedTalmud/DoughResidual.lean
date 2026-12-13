import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:6:2. Judah bar Pazi participates in the report explaining why the mishnah explicitly includes challah. Compare the anonymous remainder requirement in 1:6:1,4.
MODEL: Assume an otherwise effective designation. Contrast the rejected profane hypothesis with the report that the listed consequences can apply. No treatment of culpability or permission to delay.
-/
namespace Talmud.DoughResidual
open Catalog

def proper (total part : Nat) := 0 < part ∧ part < total

def teaching (reporter : Person) (consequences : Prop) (total part : Nat) :=
  reporter = «rabbi-yehudah-b-pazi» ∧ (proper total part → consequences)

def profane (consequences : Prop) := ¬ consequences

theorem distinguishes (total part : Nat) :
    (¬ ∃ p, teaching «rabbi-yehudah-b-pazi» p total part ∧ profane p) ↔
    proper total part := by
  unfold teaching profane
  constructor
  · intro h
    exact Classical.byContradiction fun bad =>
      h ⟨False,⟨rfl, bad⟩, fun x => x⟩
  · rintro good ⟨p,⟨_,hp⟩,np⟩
    exact np (hp good)

theorem whole (n : Nat) :
    ∃ p, teaching «rabbi-yehudah-b-pazi» p n n ∧ profane p := by
  exact ⟨False, by simp [teaching, profane, proper]⟩

theorem feasible (n : Nat) : (∃ k, proper n k) ↔ 2 ≤ n := by
  unfold proper
  constructor
  · rintro ⟨k,h⟩
    omega
  · exact fun h => ⟨1, by omega⟩

theorem split (n k : Nat) : proper n k ↔ proper n (n-k) := by
  unfold proper
  omega

end Talmud.DoughResidual
