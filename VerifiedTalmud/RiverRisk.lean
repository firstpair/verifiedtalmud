import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 73a:18. Rava rejects the buyers’ demand following an unusual closure of the Malka River (§§16–18).
MODEL: Separate the buyers’ broad reading from Rava’s uncommon-event limitation. No general liability formula.
-/
namespace Talmud.RiverRisk
open Catalog

def covers (v : Person) (accepted rare : Prop) :=
  accepted ∧ (v=«rav-pappa» ∨ v=«rav-huna-b-r-yehoshua» ∨ ¬rare)

theorem dispute (a r : Prop) :
    (covers «rav-pappa» a r ∧ covers «rav-huna-b-r-yehoshua» a r ∧
     ¬covers «rava» a r) ↔ a ∧ r := by
  simp [covers, «rava», «rav-pappa», «rav-huna-b-r-yehoshua»]; grind

theorem portfolio (a r : Nat → Prop) :
    ((∀ i, covers «rav-pappa» (a i) (r i)) ∧
      ¬ ∀ i, covers «rava» (a i) (r i)) ↔
    (∀ i, a i) ∧ ∃ i, r i := by
  simp [covers, «rava», «rav-pappa», «rav-huna-b-r-yehoshua»]; grind

end Talmud.RiverRisk
