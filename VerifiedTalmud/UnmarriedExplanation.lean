import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 75a:3-4. Rav Pappa invokes family reputation. Rav Aḥa son of Rav Ika invokes broader conduct. The first two speakers’ positions are left unordered.
MODEL: Compare explanatory grounds only, holding the preliminary married case fixed and testing the two proposed supplements.
-/
namespace Talmud.UnmarriedExplanation
open Catalog

def test (v : Person) (married reputation conduct : Prop) := (v=«rav-pappa» ∧ (married ∨ reputation)) ∨ (v=«rav-aha-b-rav-iqa» ∧ (married ∨ conduct))

theorem criterion (m r c : Prop) :
    ¬(test «rav-pappa» m r c ↔ test «rav-aha-b-rav-iqa» m r c) ↔ ¬m ∧ ¬(r ↔ c) := by
  simp [test,«rav-pappa»,«rav-aha-b-rav-iqa»] at * <;> grind

theorem boundary (m r c : Prop) :
    test «rav-pappa» m r c ∧ test «rav-aha-b-rav-iqa» m r c ∧ ¬(r ∧ c) ↔ m ∧ ¬(r ∧ c) := by
  simp [test,«rav-pappa»,«rav-aha-b-rav-iqa»] at * <;> grind

end Talmud.UnmarriedExplanation
