import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 57a:4. Rabbi Levi contrasts freely available herbs with those in a garden. The competing reading concerns meat.
MODEL: Limit the analogy to acquisition without prior title. Admit owner consent as an independent route and distinguish cultivation from title when testing the gloss.
-/
namespace Talmud.WildHerbsPermission
open Catalog

def test (v : Person) (byTitle ownerless cultivated consent : Prop) := v=«rabbi-levi» ∧ (consent ∨ byTitle ∧ ownerless ∨ ¬byTitle ∧ ¬cultivated)

theorem criterion (o c p : Prop) :
    (test «rabbi-levi» True o c p ↔ test «rabbi-levi» False o c p) ↔ p ∨ (o ↔ ¬c) := by
  simp [test] at * <;> grind

theorem boundary (o c p : Prop) :
    test «rabbi-levi» False o c p ∧ ¬test «rabbi-levi» True o c p ↔ ¬p ∧ ¬c ∧ ¬o := by
  simp [test] at * <;> grind

end Talmud.WildHerbsPermission
