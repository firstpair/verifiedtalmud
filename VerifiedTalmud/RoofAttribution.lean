import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 2:3:2. Rav and Samuel are paired without specifying who takes which reading.
MODEL: Split the pair into the reader requiring majority shade in this gloss and the other reader. Test the effect of swapping them.
-/
namespace Talmud.RoofAttribution
open Catalog

def assignment (r s holder other : Person) :=
  (holder=r ∧ other=s) ∨ (holder=s ∧ other=r)

theorem notIdentified (p : Person) :
    ¬ (∀ x y, assignment «rav» «shmuel-(amora)» x y → x=p) := by
  intro h
  have a := h _ _ (Or.inl ⟨rfl,rfl⟩)
  have b := h _ _ (Or.inr ⟨rfl,rfl⟩)
  exact (by decide : «rav» ≠ «shmuel-(amora)») (a.trans b.symm)

theorem forceOther (x y : Person) (h : assignment «rav» «shmuel-(amora)» x y) :
    (x≠«rav» ↔ y=«rav») ∧ (x≠«shmuel-(amora)» ↔ y=«shmuel-(amora)») := by
  have e : «rav» ≠ «shmuel-(amora)» := by decide
  unfold assignment at h; grind

end Talmud.RoofAttribution
