import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 20a:13-14. Rava questions Ulla’s identification of the dargash by the requirement to overturn beds.
MODEL: Test the objection before further replies. Assume the proposed identification makes it a household bed and such beds require overturning. Contrast the stated permission to stand it upright without overturning.
-/
namespace Talmud.MourningBedObjection
open Catalog

def test (v w : Person) (i b u : Prop) := v=«ulla» ∧ w=«rava» ∧ ((i → b) ∧ (b → u))

theorem criterion (i b u : Prop) (h : test «ulla» «rava» i b u) (q : ¬u) :
    ¬i ∧ ¬b ∧ ¬test «ulla» «rava» True b u := by
  simp [test,«ulla»,«rava»] at * <;> grind

theorem boundary (i u : Prop) :
    (∃ b : Prop, test «ulla» «rava» i b u) ↔ (i → u) := by
  constructor
  · rintro ⟨b,h⟩
    simp [test] at h
    grind
  · intro h
    exact ⟨i, by simp [test] <;> grind⟩

end Talmud.MourningBedObjection
