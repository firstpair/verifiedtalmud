import VerifiedTalmud.Catalog

namespace Talmud.DebtTransfer
open Catalog

/- SOURCE: Jerusalem Kiddushin 3:4:3–4.
MODELING: Levi became poor after assignment. Liability is binary per assignment, with no partial payment or independent ground assumed. In the merchant analogy negligence and deception remain separate predicates. No bridge between them is supplied. -/

def report (speaker source : Person) (liable : Nat → Prop) (fraud : Nat → Prop) :=
  speaker = «rabbi-yaakov-b-acha» ∧ source = «rabbi-ammi» ∧
  ∀ i, (¬ fraud i → ¬ liable i) ∧ (fraud i → liable i)

theorem recover {l f : Nat → Prop}
    (h : report «rabbi-yaakov-b-acha» «rabbi-ammi» l f) : l = f := by
  funext i
  exact propext ⟨fun hl => Classical.byContradiction fun hn => (h.2.2 i).1 hn hl, (h.2.2 i).2⟩

theorem cannotPool {l f : Nat → Prop} {i j : Nat}
    (h : report «rabbi-yaakov-b-acha» «rabbi-ammi» l f) (a : f i) (b : ¬ f j) :
    ¬ (∀ k, l k) ∧ ¬ (∀ k, ¬ l k) := by
  rw [recover h]
  exact ⟨fun t => b (t j), fun t => t i a⟩


theorem negligenceUnderdetermines (negligent : Nat → Prop) (i : Nat) :
    ∃ l f g, report «rabbi-yaakov-b-acha» «rabbi-ammi» l f ∧
      report «rabbi-yaakov-b-acha» «rabbi-ammi» g g ∧
      (l i ↔ negligent i) ∧ (g i ↔ ¬ negligent i) := by
  refine ⟨negligent,negligent,fun k => ¬ negligent k,?_,?_,Iff.rfl,Iff.rfl⟩
  · exact ⟨rfl,rfl,fun _ => ⟨id,id⟩⟩
  · exact ⟨rfl,rfl,fun _ => ⟨id,id⟩⟩

end Talmud.DebtTransfer
