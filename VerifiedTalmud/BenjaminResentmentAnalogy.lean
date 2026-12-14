import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 16b:3. Rabbi Elazar reads Joseph’s reference to Benjamin as an assurance to his brothers.
MODEL: Track lack of resentment toward Benjamin and toward the brothers together with an outward assurance. Match the comparison and the claimed agreement of speech and heart.
-/
namespace Talmud.BenjaminResentmentAnalogy
open Catalog

def test (v w z : Person) (b r s : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«joseph» ∧ z=«benjamin» ∧ (b ↔ r) ∧ (r ↔ s)

theorem criterion (b r s : Prop) (p : test «rabbi-elazar-b-pedat» «joseph» «benjamin» b r s) :
    (b ↔ s) ∧ ¬test «rabbi-elazar-b-pedat» «joseph» «benjamin» b (¬r) s := by
  simp [test,«rabbi-elazar-b-pedat»,«joseph»,«benjamin»] at * <;> grind

theorem boundary (b s : Prop) :
    (test «rabbi-elazar-b-pedat» «joseph» «benjamin» b True s ∨ test «rabbi-elazar-b-pedat» «joseph» «benjamin» b False s) ↔ (b ↔ s) := by
  simp [test,«rabbi-elazar-b-pedat»,«joseph»,«benjamin»] at * <;> grind

end Talmud.BenjaminResentmentAnalogy
