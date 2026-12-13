import VerifiedTalmud.Catalog

namespace Talmud.HerbSequence
open Catalog
set_option autoImplicit false

/- Distinguish "not only together" from "never together". -/
def reading (speaker exemplar : Person) (joined separate : Prop) :=
  speaker = «rav-ashi» ∧ exemplar = «hillel» ∧ joined ∧ separate

theorem disjunction (j s : Prop) (h : reading «rav-ashi» «hillel» j s) :
    ¬(j ∧ ¬s) ∧ ¬(s ∧ ¬j) := by
  unfold reading at h
  grind

theorem extra_word (s : Prop) (hs : s) :
    (∃ j, reading «rav-ashi» «hillel» j s) ∧
    (∃ j : Prop, ¬(j ∧ ¬s) ∧ ¬reading «rav-ashi» «hillel» j s) := by
  exact ⟨⟨True,rfl,rfl,trivial,hs⟩,⟨False,fun h => h.1,fun h => h.2.2.1⟩⟩

theorem mixed_level_open (later : Prop) :
    ∃ valid : Bool → Bool → Prop,
      reading «rav-ashi» «hillel» (valid true true) (valid true false) ∧
      (valid false true ↔ later) := by
  refine ⟨fun same joined => same = true ∨ joined = false ∨ later,?_⟩
  simp [reading]

end Talmud.HerbSequence
