import VerifiedTalmud.Catalog

namespace Talmud.BundledLeaf
open Catalog
set_option autoImplicit false

/-! Chullin 6b:5 and 7a:4–9. MODELING: restrict the possible
explanations of the act to exemption or one of the four objections.
The reported meal alone is not an observation of exemption. -/
structure Record where
  bundled : Prop
  inadvertent : Person → Prop
  remote : Person → Prop
  unseen : Person → Person → Prop

def explains (r : Record) (witness eater : Person) (exempt : Prop) :=
  exempt ∨ ¬ r.bundled ∨ r.inadvertent eater ∨ r.remote eater ∨ r.unseen witness eater

def entails (r : Record) (witness eater : Person) :=
  ∀ exempt, explains r witness eater exempt → exempt

theorem needed (r : Record) (w e : Person) :
    entails r w e ↔ r.bundled ∧ ¬ r.inadvertent e ∧ ¬ r.remote e ∧ ¬ r.unseen w e := by
  constructor
  · intro h
    have k := h False
    simpa [explains] using k
  · unfold entails explains
    grind

theorem final_objection (r : Record) (b : r.bundled)
    (i : ¬ r.inadvertent «rabbi-meir») (d : ¬ r.remote «rabbi-meir») :
    entails r «joshua-b-zeruz» «rabbi-meir» ↔
      ¬ r.unseen «joshua-b-zeruz» «rabbi-meir» := by
  rw [needed]
  simp [b,i,d]

theorem different_witness (w : Person) (h : w ≠ «joshua-b-zeruz») :
    ∃ r, entails r «joshua-b-zeruz» «rabbi-meir» ∧ ¬ entails r w «rabbi-meir» := by
  refine ⟨⟨True, fun _ => False, fun _ => False, fun x _ => x ≠ «joshua-b-zeruz»⟩,?_⟩
  simp [needed,h]

/-- Compare a general premise about the animals of the righteous
with the evidence of one animal. No miracles are postulated. -/
theorem animal_example_insufficient :
    ∃ (escaped : Person → Prop) (r : Record),
      escaped «rabbi-pinchas-b-yair» ∧
      ((∀ owner, escaped owner) → ¬ r.inadvertent «rabbi-meir») ∧
      r.bundled ∧ ¬ r.remote «rabbi-meir» ∧ ¬ r.unseen «joshua-b-zeruz» «rabbi-meir» ∧
      ¬ entails r «joshua-b-zeruz» «rabbi-meir» := by
  refine ⟨fun p => p = «rabbi-pinchas-b-yair»,
    ⟨True,fun _ => True,fun _ => False,fun _ _ => False⟩,rfl,?_,by simp [needed]⟩
  intro all
  exact False.elim ((by decide : «rabbi-meir» ≠ «rabbi-pinchas-b-yair») (all «rabbi-meir»))

/-- Independent territorial argument: a place initially included
but omitted on the return from Babylonia. -/
def remains (first renewed permanent : Prop) := renewed ∨ first ∧ permanent

theorem counterexample_to_permanence (first renewed : Prop) :
    (¬ (remains first renewed True ↔ remains first renewed False)) ↔
    first ∧ ¬ renewed := by
  unfold remains
  grind

theorem restrict_conclusion (sameArea : Prop) :
    (∀ localExempt cityExempt : Prop,
      localExempt → (sameArea → localExempt → cityExempt) → cityExempt) ↔ sameArea := by
  constructor
  · exact fun h => h True sameArea trivial (fun k _ => k)
  · exact fun h _ _ leaf bridge => bridge h leaf

end Talmud.BundledLeaf
