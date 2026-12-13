import VerifiedTalmud.Catalog
/-! 25a:7–9. Represent an interpretation by the set of acts that would fulfill the oath. Compare readings pointwise. Moses and the divine intention are taken together as the stipulated reading. -/
namespace Talmud.OathIntent
open Catalog

def stipulation : List String := ["שלא", "על", "דעתכם", "אני", "משביע", "אתכם", "אלא", "על", "דעתי", "ועל", "דעת", "המקום"]

def accepts (speaker : Person) (stipulated _private : Nat → Prop) (act : Nat) :=
  speaker = «moses» ∧ stipulated act
theorem independent (s a b : Nat → Prop) (i : Nat) :
    accepts «moses» s a i ↔ accepts «moses» s b i := Iff.rfl
theorem loophole (s a : Nat → Prop) :
    (∃ i, a i ∧ ¬accepts «moses» s a i) ↔ ¬(∀ i, a i → s i) := by
  classical
  simp [accepts]
theorem witness : ∃ s a : Nat → Prop, (∃ i, s i ∧ a i) ∧ (∃ j, a j ∧ ¬accepts «moses» s a j) :=
  ⟨fun n => n = 0,fun _ => True,⟨0,rfl,trivial⟩,⟨1,trivial,fun h => Nat.noConfusion h.2⟩⟩

end Talmud.OathIntent
