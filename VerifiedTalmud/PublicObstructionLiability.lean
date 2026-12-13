import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 118b:4-6. The attempted reconciliation with Rabbi Yehuda distinguishes permission from compensation before the baraita rejects it.
MODEL: Compare liability for damage under the proposed reconciliation and the reported exemption for permitted obstructions. Assume ordinary liability outside permission and exclude the separate mitzva case.
-/
namespace Talmud.PublicObstructionLiability
open Catalog

def test (v : Person) (p d q : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (d ∧ (q ∨ ¬p))

theorem criterion (p d : Prop) :
    (test «rabbi-yehudah-b-ilai» p d True ∧ ¬test «rabbi-yehudah-b-ilai» p d False) ↔ p ∧ d := by
  simp [test] at * <;> grind

theorem boundary (d q : Prop) :
    (test «rabbi-yehudah-b-ilai» False d q ∧ ¬test «rabbi-yehudah-b-ilai» True d q) ↔ d ∧ ¬q := by
  simp [test] at * <;> grind

end Talmud.PublicObstructionLiability
