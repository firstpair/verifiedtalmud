import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 66b:7. Rav’s pride argument and Resh Lakish’s anger argument (§§6–8) have parallel conclusions.
MODEL: Compare sufficient conditions on the same scholar or prophet. The reported losses are episodic.
-/
namespace Talmud.ParallelLoss
open Catalog

def explains (v : Person) (pride anger loss : Prop) :=
  ((v=«rav» ∧ pride) ∨ (v=«rabbi-shimon-b-lakish» ∧ anger)) → loss

theorem joint (p a l : Prop) :
    (explains «rav» p a l ∧ explains «rabbi-shimon-b-lakish» p a l) ↔
    l ∨ (¬p ∧ ¬a) := by
  simp [explains,«rav»,«rabbi-shimon-b-lakish»]; grind

theorem separate (p a : Prop) :
    (∀ l, explains «rav» p a l ↔ explains «rabbi-shimon-b-lakish» p a l) ↔ (p↔a) := by
  simp [explains,«rav»,«rabbi-shimon-b-lakish»]
  constructor
  · intro h; have b := h False; grind
  · intro h; grind

def cited (v subject : Person) :=
  (v=«rav» ∧ (subject=«hillel» ∨ subject=«deborah»)) ∨
  (v=«rabbi-shimon-b-lakish» ∧ (subject=«moses» ∨ subject=«elisha»))

def prophetic (p : Person) := p=«deborah» ∨ p=«elisha»

theorem sameRole (classify : Prop → Prop) :
    ¬∀ p, cited «rav» p ↔ classify (prophetic p) := by
  intro h
  have a := h «deborah»
  have b := h «elisha»
  simp [cited,prophetic,«deborah»,«elisha»,«hillel»,«rav»,«rabbi-shimon-b-lakish»] at a b
  contradiction

theorem uniqueExamples (x : Person) :
    ¬ (cited «rav» x ∧ cited «rabbi-shimon-b-lakish» x) := by
  simp [cited,«deborah»,«elisha»,«hillel»,«moses»,«rav»,«rabbi-shimon-b-lakish»]
  grind

end Talmud.ParallelLoss
