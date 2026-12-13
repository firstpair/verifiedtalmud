import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:3:2. Rav invokes a possible claim to a head covering, Samuel recognizes the woman’s acquisition.
MODEL: Model retention of the contested article by concession or by independent title, keeping other garments outside the comparison.
-/
namespace Talmud.GarmentClaimAgainstEstate
open Catalog

def test (v : Person) (c d : Prop) := d ∧ (v=«rav» ∧ c ∨ v=«shmuel-(amora)»)

theorem criterion (c d : Prop) :
    test «shmuel-(amora)» c d ∧ ¬test «rav» c d ↔ d ∧ ¬c := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c d : Prop) :
    (test «rav» c d ↔ test «shmuel-(amora)» c d) ↔ (d → c) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.GarmentClaimAgainstEstate
