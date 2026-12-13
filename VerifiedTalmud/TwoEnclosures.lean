import VerifiedTalmud.Catalog
/-! SOURCE Sukkah 7b:1–5. Rava gives two examples. MODELING Test rival explanations requiring either two complete walls or four recognized sides. No claim about enclosures lacking both features. -/
namespace Talmud.TwoEnclosures
open Catalog

def mentions (p : Person) (two four : Prop) :=
  p = «rava» ∧ ((two ∧ ¬four) ∨ (¬two ∧ four))
def accepts (needTwo needFour two four : Prop) := (needTwo → two) ∧ (needFour → four)
theorem noRestriction (a b : Prop) :
    (∀ x y, mentions «rava» x y → accepts a b x y) ↔ ¬a ∧ ¬b := by
  constructor
  · intro h
    exact ⟨(h False True ⟨rfl,Or.inr ⟨id,trivial⟩⟩).1,
      (h True False ⟨rfl,Or.inl ⟨trivial,id⟩⟩).2⟩
  · exact fun h _ _ _ => ⟨fun x => False.elim (h.1 x),fun y => False.elim (h.2 y)⟩
theorem oneAlone (x y : Prop) (h : mentions «rava» x y) :
    ∃ a b, accepts a b x y ∧ ¬accepts a b y x := by
  refine ⟨x,y,⟨id,id⟩,?_⟩
  rcases h.2 with ⟨u,v⟩|⟨u,v⟩
  · exact fun k => v (k.1 u)
  · exact fun k => u (k.2 v)
theorem beyond : (∀ x y, mentions «rava» x y → x ∨ y) ∧ ¬(False ∨ False) := by
  simp [mentions]
  grind

end Talmud.TwoEnclosures
