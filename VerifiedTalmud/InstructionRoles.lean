import VerifiedTalmud.Catalog
/-! Zevachim 116b:4–5. SOURCE: distinguish instruction from
agency. MODEL: track only the division of roles. Under the reading that
the two young men perform the service, neither of the two named recipients
of Rava's instructions performs it. No identity is invented for either youth. -/
namespace Talmud.InstructionRoles
open Catalog

def addressed (sender p : Person) := sender=«rava» ∧ (p=«rav-safra» ∨ p=«rav-aha-b-rav-huna»)
def distinct (x y : Person) := x≠y ∧ ¬addressed «rava» x ∧ ¬addressed «rava» y
def delegation (sender x y : Person) (acts : Person → Prop) :=
  sender=«ifera-hurmiz» ∧ distinct x y ∧ ∀ p, acts p ↔ p=x ∨ p=y

theorem separate (x y : Person) (acts : Person → Prop)
    (h : delegation «ifera-hurmiz» x y acts) (p : Person) (r : addressed «rava» p) : ¬acts p := by
  intro a
  rcases (h.2.2 _).mp a with rfl|rfl
  · exact h.2.1.2.1 r
  · exact h.2.1.2.2 r

theorem both (x y : Person) (acts : Person → Prop) (h : delegation «ifera-hurmiz» x y acts) :
    ¬acts «rav-safra» ∧ ¬acts «rav-aha-b-rav-huna» := by
  exact ⟨separate _ _ _ h _ ⟨rfl,Or.inl rfl⟩,separate _ _ _ h _ ⟨rfl,Or.inr rfl⟩⟩

theorem exist (x y : Person) (d : distinct x y) :
    ∃ acts, delegation «ifera-hurmiz» x y acts ∧ acts x ∧ acts y := by
  exact ⟨fun p => p=x ∨ p=y,⟨rfl,d,fun _ => Iff.rfl⟩,Or.inl rfl,Or.inr rfl⟩

theorem reversed (x y : Person) (acts : Person → Prop) :
    delegation «ifera-hurmiz» x y acts ↔ delegation «ifera-hurmiz» y x acts := by
  simp only [delegation,distinct]
  grind

end Talmud.InstructionRoles
