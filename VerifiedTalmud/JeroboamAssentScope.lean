import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 101b:15. Rabbi Yehuda describes Jeroboam’s solicitation of blanket assent and the righteous elder’s objection to a particular demand.
MODEL: Let a signify general assent, r a real demand rather than a test, and p willingness to comply with the disputed act. Compare unconditional assent with the reading limiting its scope to real demands.
-/
namespace Talmud.JeroboamAssentScope
open Catalog

def test (v w : Person) (c a r p : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«yerovam-(son-of-nebat)» ∧ ((a ∧ (¬c ∨ r)) → p)

theorem criterion (a r p : Prop) :
    test «rabbi-yehudah-b-ilai» «yerovam-(son-of-nebat)» True a r p ∧ ¬test «rabbi-yehudah-b-ilai» «yerovam-(son-of-nebat)» False a r p ↔ a ∧ ¬r ∧ ¬p := by
  simp [test,«rabbi-yehudah-b-ilai»,«yerovam-(son-of-nebat)»] at * <;> grind

theorem boundary (a r : Prop) :
    (test «rabbi-yehudah-b-ilai» «yerovam-(son-of-nebat)» True a r False ↔ test «rabbi-yehudah-b-ilai» «yerovam-(son-of-nebat)» False a r False) ↔ (¬a ∨ r) := by
  simp [test,«rabbi-yehudah-b-ilai»,«yerovam-(son-of-nebat)»] at * <;> grind

end Talmud.JeroboamAssentScope
