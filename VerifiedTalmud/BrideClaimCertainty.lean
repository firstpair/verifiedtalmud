import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 16a:2-4. The discussion limits Rabban Gamliel’s credibility rule to a certain claim against uncertainty, then considers majority evidence.
MODEL: Hold her claim certain without witnesses and compare whether a favorable majority can convert his definite denial into effective uncertainty. The majority proposal explains the question.
-/
namespace Talmud.BrideClaimCertainty
open Catalog

def test (v : Person) (d m r : Prop) := v=«rabban-gamliel» ∧ (¬d ∨ (m ∧ r))

theorem criterion (d m : Prop) :
    test «rabban-gamliel» d m True ∧ ¬test «rabban-gamliel» d m False ↔ d ∧ m := by
  simp [test] at * <;> grind

theorem boundary (m r : Prop) :
    (test «rabban-gamliel» True m r ↔ test «rabban-gamliel» False m r) ↔ m ∧ r := by
  simp [test] at * <;> grind

end Talmud.BrideClaimCertainty
