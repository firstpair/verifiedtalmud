import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 24a:16. Shmuel's first distinction at 24a:14 fails on returning doves in 24a:15. The revised explanation adds responsibility for feeding.
MODEL: classify only the comparison in the passage. Other cases and Rav Mari’s alternative are separate.
-/
namespace Talmud.CoopDistinction
open Catalog

def old (v : Person) (returns : Prop) :=
  v = «shmuel-(amora)» ∧ returns
def revised (v : Person) (returns fed : Prop) :=
  old v returns ∧ fed

theorem revision (r f : Prop) :
    ¬(old «shmuel-(amora)» r ↔ revised «shmuel-(amora)» r f) ↔ r ∧ ¬f := by
  simp [revised,old]

theorem noReturnClassifier (both : Prop) (h : both) :
    ¬∃ test : Prop → Prop,
      (test both ↔ revised «shmuel-(amora)» both True) ∧
      (test both ↔ revised «shmuel-(amora)» both False) := by
  simp [revised,old,h]

theorem necessaryFeature (fn : Prop → Prop)
    (fit : ∀ f, fn f ↔ revised «shmuel-(amora)» True f) :
    (∀ f, fn f ↔ f) ∧ ¬(fn True ↔ fn False) := by
  simp [revised,old] at fit
  exact ⟨fit,by simp [fit]⟩

end Talmud.CoopDistinction
