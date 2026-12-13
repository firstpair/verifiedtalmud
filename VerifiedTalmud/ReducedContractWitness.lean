import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 9:7:4. Rabbi Yirmeyah asks whether a single payment witness and a single reduction witness have the same effect. The answer invokes contradiction of two.
MODEL: Restrict to the proposed oath ground under otherwise identical evidence and distinguish a reduction that contradicts the document.
-/
namespace Talmud.ReducedContractWitness
open Catalog

def test (v : Person) (a r t : Prop) := v=«rabbi-yirmeyah» ∧ (a ∧ ¬(r ∧ t))

theorem criterion (a t : Prop) :
    test «rabbi-yirmeyah» a False t ∧ ¬test «rabbi-yirmeyah» a True t ↔ a ∧ t := by
  simp [test] at * <;> grind

theorem boundary (a r : Prop) :
    test «rabbi-yirmeyah» a r False ∧ ¬test «rabbi-yirmeyah» a r True ↔ a ∧ r := by
  simp [test] at * <;> grind

end Talmud.ReducedContractWitness
