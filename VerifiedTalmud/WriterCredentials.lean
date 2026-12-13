import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 61b:4-5. Rav Pappa separates the writer’s standing from that of an amulet and leaves the single recipient question open.
MODEL: Restrict to the three settled profiles and the open one. Model the two proposed answers for the writer only, without asserting efficacy.
-/
namespace Talmud.WriterCredentials
open Catalog

def test (v : Person) (manyItems manyPatients repeated acceptSingle : Prop) := v=«rav-pappa» ∧ manyItems ∧ (manyPatients ∨ acceptSingle) ∧ (repeated → manyPatients)

theorem uncertainty (i p r : Prop) :
    (test «rav-pappa» i p r True ∧ ¬test «rav-pappa» i p r False) ↔ i ∧ ¬p ∧ ¬r := by
  simp [test] at * <;> grind

theorem independence :
    test «rav-pappa» True True False False ∧ ¬test «rav-pappa» False True True True := by
  simp [test] at * <;> grind

end Talmud.WriterCredentials
