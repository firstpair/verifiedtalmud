import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 112a:3-4. Rav Nahman responds to Rav Dimi’s placement question by distinguishing salt and vinegar, with an explanation in terms of persistent substance.
MODEL: Track consistency of the explanation for adjacent vessels only. Let s mark salt versus vinegar, p the risk of distinct residue, and b a bar from that risk. No general mixture rule is inferred.
-/
namespace Talmud.AdjacentSaltConcern
open Catalog

def test (v w : Person) (s p b : Prop) := v=«rav-dimi» ∧ w=«rav-nachman-b-yaakov» ∧ ((s ↔ p) ∧ (p ↔ b))

theorem criterion (s p b : Prop) (q : test «rav-dimi» «rav-nachman-b-yaakov» s p b) :
    (s ↔ b) ∧ ¬test «rav-dimi» «rav-nachman-b-yaakov» (¬s) p b := by
  simp [test,«rav-dimi»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (s p b : Prop) (h : ¬test «rav-dimi» «rav-nachman-b-yaakov» s p b) :
    test «rav-dimi» «rav-nachman-b-yaakov» s (¬p) b ↔ (s ↔ b) := by
  simp [test,«rav-dimi»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.AdjacentSaltConcern
