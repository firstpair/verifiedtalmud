import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 5b:16. Aha bar Abba challenges the proposed Sabbatical exception even on Akiva's view. Another answer adduces the offering's own remainder.
MODEL: Compare three proposed permitting effects, separating each dialectical stage. No decision on the independent status of foreign crops.
-/
namespace Talmud.OmerDistinction
open Catalog

def distinguishes (objector localView : Person) (foreignCrop remainder : Prop) :=
  localView ≠ «rabbi-akiva» ∨ (objector = «rav-aha-b-abba» ∧ foreignCrop) ∨ remainder

theorem external (f : Prop) :
    distinguishes «rav-aha-b-abba» «rabbi-akiva» f False ↔ f := by
  simp [distinguishes]

theorem resistant (f : Prop) :
    distinguishes «rav-aha-b-abba» «rabbi-akiva» f True ∧
    distinguishes «rav-aha-b-abba» «rabbi-akiva» (¬ f) True := by
  simp [distinguishes]

theorem exhaustion (f r : Prop) :
    ¬ distinguishes «rav-aha-b-abba» «rabbi-akiva» f r ↔ ¬ f ∧ ¬ r := by
  simp [distinguishes,not_or]

end Talmud.OmerDistinction
