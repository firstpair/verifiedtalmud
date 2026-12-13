import VerifiedTalmud.Catalog

namespace Talmud.PeahMinority
open Catalog

/- SOURCE: Jerusalem Talmud Peah 4:1:1–5.
MODELING: Compare the three tree classes of the danger discussion on a common partition. Use Meir as supplied in brackets. For a vote, assume the same single-request rule extends to the class assigned by each reading, without inferring anything about unanimity. -/

inductive Crop where | vineOrPalm | smoothNut | otherTree
open Crop
def divide (p : Person) (x : Crop) :=
  x = vineOrPalm ∨ (p = «shimon-bar-yochai» ∧ x = smoothNut) ∨ p = «rabbi-meir»
def supported (p : Person) (x : Crop) (forDivision forPicking : Nat) :=
  (divide p x ∧ 0 < forDivision) ∨ (¬divide p x ∧ 0 < forPicking)

theorem middle (x : Crop) :
    (divide «shimon-bar-yochai» x ∧ x ≠ vineOrPalm) ↔ x = smoothNut := by
  have h : «shimon-bar-yochai» ≠ «rabbi-meir» := by decide
  cases x <;> simp [divide,h]

theorem larger (x : Crop) :
    (divide «rabbi-meir» x ∧ ¬ divide «shimon-bar-yochai» x) ↔ x = otherTree := by
  have h : «shimon-bar-yochai» ≠ «rabbi-meir» := by decide
  cases x <;> simp [divide,h]

theorem minority (n : Nat) (majority : n > 1) :
    supported «shimon-bar-yochai» smoothNut 1 n ∧
    divide «shimon-bar-yochai» smoothNut ∧ ¬ (1 ≥ n) := by
  have a : divide «shimon-bar-yochai» smoothNut := .inr (.inl ⟨rfl,rfl⟩)
  exact ⟨.inl ⟨a,by decide⟩,a,by omega⟩

theorem noVoteOnlyRule (d k : Nat) (hd : 0 < d) (hk : 0 < k) :
    ¬ ∃ tally : Nat → Nat → Prop, ∀ x,
      supported «shimon-bar-yochai» x d k →
      (tally d k ↔ divide «shimon-bar-yochai» x) := by
  rintro ⟨f,t⟩
  have a : divide «shimon-bar-yochai» smoothNut := .inr (.inl ⟨rfl,rfl⟩)
  have ne : «shimon-bar-yochai» ≠ «rabbi-meir» := by decide
  have b : ¬divide «shimon-bar-yochai» otherTree := by simp [divide,ne]
  have h := (t smoothNut (.inl ⟨a,hd⟩)).mpr a
  exact b ((t otherTree (.inr ⟨b,hk⟩)).mp h)

end Talmud.PeahMinority
