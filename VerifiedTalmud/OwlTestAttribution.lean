import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 23a:19-21. Rav Aha son of Rav Ika redirects the bird examination to the Rabbis, leaving Rabbi Meir’s treatment unsettled.
MODEL: An owl form is positive and another bird negative under the examined opinion. Variables m and r are the two answers. The person selects Rav Aha’s alternative or the proposed attribution to Meir.
-/
namespace Talmud.OwlTestAttribution
open Catalog

def test (v : Person) (o m r : Prop) := (v=«rav-aha-b-rav-iqa» ∧ (r ↔ o)) ∨ (v=«rabbi-meir» ∧ (m ↔ o))

theorem criterion (o m r : Prop) (q : test «rav-aha-b-rav-iqa» o m r) :
    test «rabbi-meir» o m r ↔ (m ↔ r) := by
  simp [test,«rav-aha-b-rav-iqa»,«rabbi-meir»] at * <;> grind

theorem boundary (m r : Prop) (q : ¬(m ↔ r)) :
    (test «rav-aha-b-rav-iqa» True m r ↔ test «rabbi-meir» False m r) ∧ ¬(test «rav-aha-b-rav-iqa» True m r ↔ test «rabbi-meir» True m r) := by
  simp [test,«rav-aha-b-rav-iqa»,«rabbi-meir»] at * <;> grind

end Talmud.OwlTestAttribution
