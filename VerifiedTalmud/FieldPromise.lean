import VerifiedTalmud.Catalog

namespace Talmud.FieldPromise
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 8:4:5.
MODELING: Only the stipulated confident promise of field vegetables for a loaf. Compare causal accounts on the stated premise that availability is the relevant distinction. -/

def reasoning (p : Person) (available permitted : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∨ p = «rabbi-nehemiyah») ∧
  ¬ available ∧ ¬ permitted

theorem incompatible (a b ok : Prop) (h : reasoning «rabbi-nehemiyah» a ok)
    (abundant : b) : ¬ (a ↔ b) ∧ ¬ (ok ↔ b) := by
  exact ⟨fun e => h.2.1 (e.mpr abundant),fun e => h.2.2 (e.mpr abundant)⟩

theorem commonTest (a b ok : Prop) (h : reasoning «rabbi-yehudah-b-ilai» a ok)
    (sages : b) :
    ∃ test : Prop → Prop, (test a ↔ ok) ∧ test b ∧
      ∀ x y : Prop, (x → y) → test x → test y := by
  exact ⟨id,⟨fun x => (h.2.1 x).elim,fun x => (h.2.2 x).elim⟩,sages,fun _ _ f => f⟩

theorem forcedTest (a b ok : Prop) (h : reasoning «rabbi-nehemiyah» a ok)
    (sages : b) (test : Prop → Prop) (reject : test a ↔ ok) (permit : test b) :
    ∀ x, test x ↔ x := by
  intro x
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hn
    have e : x = a := propext ⟨fun u => (hn u).elim,fun v => (h.2.1 v).elim⟩
    rw [e] at hx
    exact h.2.2 (reject.mp hx)
  · intro hx
    have e : x = b := propext ⟨fun _ => sages,fun _ => hx⟩
    rw [e]
    exact permit

end Talmud.FieldPromise
