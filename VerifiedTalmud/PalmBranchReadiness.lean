import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 50a:5-8. Rav requires binding palm branches for seats while Shmuel accepts prior intent and Rav Asi cites an additional route by sitting.
MODEL: Model increasingly permissive tests, assuming deliberate binding suffices for all. Select the third route by c without resolving the identity of Rav Asi.
-/
namespace Talmud.PalmBranchReadiness
open Catalog

def test (v : Person) (c b i s : Prop) := b ∨ (v=«shmuel-(amora)» ∧ i) ∨ (c ∧ s)

theorem criterion (b i s : Prop) :
    test «shmuel-(amora)» False b i s ∧ ¬test «rav» False b i s ↔ i ∧ ¬b := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (b i s : Prop) :
    test «shmuel-(amora)» True b i s ∧ ¬test «shmuel-(amora)» False b i s ↔ s ∧ ¬b ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.PalmBranchReadiness
