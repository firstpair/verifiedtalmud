import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 8:1:13. Eleazar citing Hoshaia distinguishes keepers. Yose bar Nehorai rejects the distinction.
MODEL: Otherwise qualifying appropriation, with pulling or placing the staff and bag as the only tests.
-/
namespace Talmud.BagAppropriation
open Catalog

def liable (v : Person) (paid pull bag : Prop) :=
  (v = «rabbi-elazar-b-pedat» ∧ (pull ∨ paid ∧ bag)) ∨
  (v = «rebbi-yose-b-rebbi-nahorai» ∧ pull)

theorem difference (p m b : Prop) :
    (liable «rabbi-elazar-b-pedat» p m b ∧ ¬ liable «rebbi-yose-b-rebbi-nahorai» p m b)
    ↔ p ∧ b ∧ ¬ m := by
  simp [liable, «rabbi-elazar-b-pedat», «rebbi-yose-b-rebbi-nahorai»]
  grind

theorem weak (p m b : Prop) (h : liable «rebbi-yose-b-rebbi-nahorai» p m b) :
    liable «rabbi-elazar-b-pedat» p m b := by
  unfold liable at *
  grind

end Talmud.BagAppropriation
