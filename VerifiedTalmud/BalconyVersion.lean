import VerifiedTalmud.Catalog

namespace Talmud.BalconyVersion
open Catalog

/- SOURCE: Eruvin 88a:3–6.
MODELING: Compare both reports of Rabbah bar Rav Huna under the stated balcony arrangement. Use Sheizvi’s pit analogy only for pouring. Model possible absorption as a proposed legal distinction, without predicting actual drainage. -/

def allows (speaker : Person) (second pouring : Prop) :=
  speaker = «rabbah-b-rav-huna» ∧ (second ∨ ¬ pouring)
def analogy (p : Person) (pit balcony : Prop) :=
  p = «rav-sheizvi» ∧ (pit → balcony)

theorem separatingCase (pour : Prop) :
    (allows «rabbah-b-rav-huna» True pour ∧ ¬ allows «rabbah-b-rav-huna» False pour) ↔
      pour := by
  simp [allows]

theorem transferTest (second : Prop) :
    analogy «rav-sheizvi» True (allows «rabbah-b-rav-huna» second True) ↔ second := by
  simp [analogy,allows]

theorem distinguishingFact (pit balcony : Prop)
    (h : pit) (k : ¬ balcony) (rule : Prop → Prop)
    (accepted : rule pit) (refused : ¬ rule balcony) :
    ∀ x : Prop, rule x ↔ x := by
  intro x
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hn
    have eq : x = balcony := propext ⟨fun e => (hn e).elim,fun e => (k e).elim⟩
    rw [eq] at hx
    exact refused hx
  · intro hx
    have eq : x = pit := propext ⟨fun _ => h,fun _ => hx⟩
    rw [eq]
    exact accepted

end Talmud.BalconyVersion
