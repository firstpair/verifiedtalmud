import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 111b:7. Rav Kahana reports contrasting decisions for a salting bowl and cut radish.
MODEL: Model a hypothetical uniform policy prohibiting every meat contact and narrower case-specific permissions. Test it against the report without identifying the speaker with an ordinal or adopting the report as law.
-/
namespace Talmud.BowlRadishSeparation
open Catalog

def test (u b r : Prop) := ¬(¬u ∧ b) ∧ (¬u ∧ r)

theorem criterion (u b r : Prop) (h : test u b r) :
    ¬u ∧ ¬b ∧ r := by
  simp [test] at * <;> grind

theorem boundary (u b : Prop) :
    (∃ r : Prop, test u b r) ↔ ¬u ∧ ¬b := by
  constructor
  · rintro ⟨r,h⟩
    grind [test]
  · intro h
    exact ⟨True,by grind [test]⟩

end Talmud.BowlRadishSeparation
