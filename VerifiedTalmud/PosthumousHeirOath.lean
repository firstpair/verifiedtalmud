import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 7:7:1. Rabbi Yohanan ben Beroka includes the posthumous son in oath-based recovery and Rabban Shimon ben Gamliel adds evidence dispensing with the oath.
MODEL: Compare sufficient routes for a posthumous heir otherwise entitled to recover. Let o be a completed oath and t the stipulated deathbed testimony. Absence of one route need not defeat another.
-/
namespace Talmud.PosthumousHeirOath
open Catalog

def test (v : Person) (o t : Prop) := o ∨ (v=«rabban-shimon-b-gamliel-(ii)» ∧ t)

theorem criterion (o t : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» o t ∧ ¬test «rabbi-yohanan-b-berokah» o t ↔ t ∧ ¬o := by
  simp [test,«rabbi-yohanan-b-berokah»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (t : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» True t ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False t ↔ ¬t) ∧ test «rabbi-yohanan-b-berokah» True t := by
  simp [test,«rabbi-yohanan-b-berokah»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.PosthumousHeirOath
