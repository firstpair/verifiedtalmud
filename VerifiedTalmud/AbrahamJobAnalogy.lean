import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 31a:6-7. Rabbi Meir transfers the love interpretation of God-fearing from Abraham to Job.
MODEL: Track the independent evidence about Abraham, the shared-expression bridge and the conclusion about Job. The relation indexes the two subjects, not the speaker.
-/
namespace Talmud.AbrahamJobAnalogy
open Catalog

def test (v w : Person) (e b j : Prop) := v=«abraham» ∧ w=«job-of-uz» ∧ ((e ∧ b → j))

theorem criterion (e b : Prop) :
    ¬test «abraham» «job-of-uz» e b False ↔ e ∧ b := by
  simp [test,«abraham»,«job-of-uz»] at * <;> grind

theorem boundary (e b j : Prop) (h : test «abraham» «job-of-uz» e b j) (q : ¬j) :
    test «abraham» «job-of-uz» e False j ∧ test «abraham» «job-of-uz» False b j ∧ (e → ¬b) := by
  simp [test,«abraham»,«job-of-uz»] at * <;> grind

end Talmud.AbrahamJobAnalogy
