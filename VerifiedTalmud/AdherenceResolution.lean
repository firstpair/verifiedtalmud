import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 21a:14. Rav Giddel transmits Zeeiri’s immersion ruling which is reconciled with the baraita by adhesion.
MODEL: In the blood case let d mean dry, a adhering and i interposing. Both reports agree on dry material and the reconciliation distinguishes moist samples.
-/
namespace Talmud.AdherenceResolution
open Catalog

def test (v w : Person) (d a i : Prop) := v=«rav-giddel» ∧ w=«zeiri» ∧ ((d → i) ∧ (¬d → (a ↔ i)))

theorem criterion (d a x : Prop) (q : test «rav-giddel» «zeiri» d a True) (k : test «rav-giddel» «zeiri» d x False) :
    ¬d ∧ a ∧ ¬x := by
  simp [test,«rav-giddel»,«zeiri»] at * <;> grind

theorem boundary (d a : Prop) :
    test «rav-giddel» «zeiri» d a True ∧ test «rav-giddel» «zeiri» d (¬a) True ↔ d := by
  simp [test,«rav-giddel»,«zeiri»] at * <;> grind

end Talmud.AdherenceResolution
