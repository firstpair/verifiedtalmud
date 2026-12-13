import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 45b:7. Two reports of Rav Gazza name different authorities and disagree on the married case.
MODEL: Treat these as rival attributions. Link the first to Yose bar Avin and the second to Yose bar Zevida conditionally, without adjudicating.
-/
namespace Talmud.CompetingGazzaReports
open Catalog

def test (v : Person) (married : Prop) := v=«rabbi-yose-b-zevida» ∨ ¬married

theorem diagnose (m : Prop) :
    (test «rabbi-yose-b-zevida» m ∧ ¬test «rebbi-yose-b-rebbu-abun» m) ↔ m := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rabbi-yose-b-zevida»] at * <;> grind

theorem robust (m n : Prop) :
    ((test «rebbi-yose-b-rebbu-abun» m ∧ test «rebbi-yose-b-rebbu-abun» n) ↔ (test «rabbi-yose-b-zevida» m ∧ test «rabbi-yose-b-zevida» n)) ↔ ¬m ∧ ¬n := by
  simp [test,«rebbi-yose-b-rebbu-abun»,«rabbi-yose-b-zevida»] at * <;> grind

end Talmud.CompetingGazzaReports
