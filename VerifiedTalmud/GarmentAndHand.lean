import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 23a:11-12. The Gemara clarifies Akiva’s garment wording by adding the grip of the hand to guard against a fall.
MODEL: Compare the initial garment-only reading as a minimum with the corrected reading and the school of Hillel’s hand condition.
-/
namespace Talmud.GarmentAndHand
open Catalog

def test (v : Person) (corrected held covered : Prop) := v=«rabbi-akiva» ∧ covered ∧ (corrected → held)

theorem criterion (h c : Prop) :
    test «rabbi-akiva» False h c ∧ ¬test «rabbi-akiva» True h c ↔ c ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (h c : Prop) :
    h ∧ ¬test «rabbi-akiva» True h c ↔ h ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.GarmentAndHand
