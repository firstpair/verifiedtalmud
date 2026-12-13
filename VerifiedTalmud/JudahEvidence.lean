import VerifiedTalmud.Catalog

namespace Talmud.JudahEvidence
open Catalog
set_option autoImplicit false

/- Formalize the contents of the cited testimony, not a causal claim.
   The family roles follow the two quotations in the argument. -/
def evidence (speaker father wife a b : Person) (loss : Person → Person → Prop) :=
  speaker = «rabbi-shmuel-b-nahmani» ∧ father = «judah» ∧ wife = «judahs-wife» ∧
  a = «er-(firstborn-son-of-judah)» ∧ b = «onan» ∧
  loss father wife ∧ loss father a ∧ loss father b

theorem no_two (loss : Person → Person → Prop)
    (h : evidence «rabbi-shmuel-b-nahmani» «judah» «judahs-wife»
      «er-(firstborn-son-of-judah)» «onan» loss) :
    ¬∃ x y, ∀ z, loss «judah» z → z = x ∨ z = y := by
  have a : «judahs-wife» ≠ «er-(firstborn-son-of-judah)» := by decide
  have b : «judahs-wife» ≠ «onan» := by decide
  have c : «er-(firstborn-son-of-judah)» ≠ «onan» := by decide
  rintro ⟨x,y,hxy⟩
  unfold evidence at h
  grind

theorem lower_bound_only (other : Person)
    (hw : other ≠ «judahs-wife») (ha : other ≠ «er-(firstborn-son-of-judah)»)
    (hb : other ≠ «onan») :
    ∃ f g, evidence «rabbi-shmuel-b-nahmani» «judah» «judahs-wife»
        «er-(firstborn-son-of-judah)» «onan» f ∧
      evidence «rabbi-shmuel-b-nahmani» «judah» «judahs-wife»
        «er-(firstborn-son-of-judah)» «onan» g ∧
      ¬f «judah» other ∧ g «judah» other := by
  exact ⟨fun p q => p = «judah» ∧ (q = «judahs-wife» ∨
      q = «er-(firstborn-son-of-judah)» ∨ q = «onan»),
    fun p _ => p = «judah»,by simp [evidence,hw,ha,hb]⟩

theorem no_universal (other : Person) (h : other ≠ «judah») :
    ∃ loss, evidence «rabbi-shmuel-b-nahmani» «judah» «judahs-wife»
      «er-(firstborn-son-of-judah)» «onan» loss ∧ ¬∃ x, loss other x := by
  exact ⟨fun p _ => p = «judah»,by simp [evidence,h]⟩

end Talmud.JudahEvidence
