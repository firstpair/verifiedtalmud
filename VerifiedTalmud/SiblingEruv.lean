import VerifiedTalmud.Catalog

namespace Talmud.SiblingEruv
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:7:1–2.
MODELING: Follow Jonah’s account as resolved in the discussion, placing Samuel with the bread criterion. Compare two brothers. Shared bread means a single place of eating, not mere financial maintenance by their father. -/

def separate (teacher : Person) (food sleep host alone : Prop) :=
  ¬ host ∧ ¬ alone ∧
    ((teacher = «shmuel-(amora)» ∧ ¬ food) ∨ (teacher = «rav» ∧ ¬ sleep))

theorem divergence (food sleep host alone : Prop) :
    separate «rav» food sleep host alone ∧
      ¬ separate «shmuel-(amora)» food sleep host alone ↔
    ¬ host ∧ ¬ alone ∧ ¬ sleep ∧ food := by
  have ne : «rav» ≠ «shmuel-(amora)» := by decide
  simp only [separate,ne,Ne.symm ne,false_and,true_and,false_or,or_false]
  constructor
  · rintro ⟨⟨a,b,c⟩,k⟩
    exact ⟨a,b,c,Classical.byContradiction fun f => k ⟨a,b,f⟩⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨a,b,c⟩,fun t => t.2.2 d⟩

theorem allowance (host alone : Prop) :
    separate «rav» False False host alone ↔ separate «shmuel-(amora)» False False host alone := by
  simp [separate]

theorem exceptions (host alone : Prop) :
    (∀ f s, ¬ separate «rav» f s host alone ∧ ¬ separate «shmuel-(amora)» f s host alone) ↔
      host ∨ alone := by
  constructor
  · intro h
    by_cases a : host
    · exact Or.inl a
    · exact Or.inr (Classical.byContradiction fun b =>
        (h False False).1 ⟨a,b,Or.inr ⟨rfl,id⟩⟩)
  · rintro (h|h) <;> simp [separate,h]

end Talmud.SiblingEruv
