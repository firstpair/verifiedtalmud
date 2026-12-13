import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 3:1:4. Yoḥanan explains the objection at installation by the accompanying incense and explicitly allows looking during removal.
MODEL: Model only these two stages and the cited ritual ground. Assume removal and installation are mutually exclusive and do not extend the permission to inscriptions.
-/
namespace Talmud.ImageRaisingRemoval
open Catalog

def test (v : Person) (installation removal incense : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬(installation ∧ removal) ∧ (removal ∨ installation ∧ ¬incense)

theorem criterion (i r : Prop) :
    test «rabbi-yochanan-b-napacha» i r False ∧ ¬test «rabbi-yochanan-b-napacha» i r True ↔ i ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (i r : Prop) :
    test «rabbi-yochanan-b-napacha» i r True ∧ test «rabbi-yochanan-b-napacha» i r False ↔ r ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.ImageRaisingRemoval
