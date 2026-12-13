import VerifiedTalmud.Catalog

namespace Talmud.CourtConsensus
open Catalog
set_option autoImplicit false

/-! Horayot 1:1:6. A hundred members in the example.
Vary the number for testing whether agreement on the ruling
forces agreement on its ground. The application of Zeira's
condition here is a question, not a settled requirement. -/
inductive Test where | assent | sharedReason
def source : Test → Person
  | .assent => «rebbi-mana-b-tanhum»
  | .sharedReason => «rav-zera»

def passes {ι : Type} (v : Test) (agrees : ι → Prop) (reason : ι → Nat) :=
  (∀ i, agrees i) ∧ (v = .sharedReason → ∀ i j, reason i = reason j)

theorem distinguishing_panel {ι : Type} (v w : Test)
    (a : source v = «rebbi-mana-b-tanhum») (b : source w = «rav-zera»)
    (votes : ι → Prop) (why : ι → Nat) :
    (passes v votes why ∧ ¬ passes w votes why) ↔
      (∀ i, votes i) ∧ ∃ i j, why i ≠ why j := by
  cases v <;> cases w <;>
    simp [source,«rebbi-mana-b-tanhum»,«rav-zera»,passes] at *
  grind

theorem smallest_panel (n : Nat) :
    (∃ votes : Fin n → Prop, ∃ why : Fin n → Nat,
      passes .assent votes why ∧ ¬ passes .sharedReason votes why) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨v,w,h⟩
    obtain ⟨_,i,j,k⟩ := (distinguishing_panel .assent .sharedReason rfl rfl v w).mp h
    have t : i ≠ j := fun e => k (congrArg w e)
    omega
  · intro h
    refine ⟨fun _ => True,Fin.val,?_⟩
    apply (distinguishing_panel .assent .sharedReason rfl rfl _ _).mpr
    exact ⟨fun _ => trivial,⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩

theorem hundred_not_enough :
    ¬ ∃ predict : (Fin 100 → Prop) → Prop, ∀ votes why,
      predict votes ↔ passes .sharedReason votes why := by
  rintro ⟨p,h⟩
  obtain ⟨votes,why,a,b⟩ := (smallest_panel 100).mpr (by decide)
  exact b ((h votes why).mp ((h votes (fun _ => 0)).mpr ⟨a.1,fun _ _ _ => rfl⟩))

/-- The earlier statement of Samuel concerns an affirmative
permission, which is stronger than a finding of exemption. -/
inductive Verdict where | permit | exempt | dissent
def aligned (outcome : Verdict) (v : Fin 100 → Verdict) := ∀ i, v i = outcome

theorem exemption_unanimous :
    ∃ v, aligned .exempt v ∧ ¬ aligned .permit v ∧
      passes .sharedReason (fun i => v i = .exempt) (fun _ => 0) := by
  exact ⟨fun _ => .exempt,fun _ => rfl,fun h => by have := h 0; contradiction,
    fun _ => rfl,fun _ _ _ => rfl⟩

end Talmud.CourtConsensus
