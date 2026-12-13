import VerifiedTalmud.Catalog

namespace Talmud.MinorCapacity
open Catalog
set_option autoImplicit false

/- Focus on the stage at which the child can acquire personally.
   Neither position turns acquisition into power to give away. -/
def profile (p : Person) (own others give : Prop) :=
  own ∧ ¬give ∧
    ((p = «rav-nachman-b-yaakov» ∧ ¬others) ∨ (p = «rav-huna» ∧ others))

theorem same_except_one :
    ∃ own give, profile «rav-nachman-b-yaakov» own False give ∧
      profile «rav-huna» own True give :=
  ⟨True,False,by simp [profile]⟩

theorem distinguish (p : Person) (o a g : Prop) (h : profile p o a g) :
    (p = «rav-huna» ↔ a) ∧ (p = «rav-nachman-b-yaakov» ↔ ¬a) := by
  have hn : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold profile at h
  grind

theorem personal_not_enough :
    ¬∃ rule : Prop → Prop → Prop, ∀ p o a g, profile p o a g → (a ↔ rule o g) := by
  rintro ⟨f,h⟩
  obtain ⟨o,g,x,y⟩ := same_except_one
  exact (h _ _ _ _ x).mpr ((h _ _ _ _ y).mp trivial)

end Talmud.MinorCapacity
