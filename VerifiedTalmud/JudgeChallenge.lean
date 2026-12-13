import VerifiedTalmud.Catalog

namespace Talmud.JudgeChallenge
open Catalog
set_option autoImplicit false

def admissible (p : Person) (evidence sign : Nat) :=
  p = «rav» ∧ evidence < sign

theorem reorder (a b t : Nat) :
    admissible «rav» a t ∧ ¬admissible «rav» b t ↔ a<t ∧ t≤b := by
  unfold admissible at *
  grind

theorem joint (a b t : Nat) :
    (admissible «rav» a t ∧ admissible «rav» b t) ↔ admissible «rav» (max a b) t := by
  simp [admissible, Nat.max_lt]

end Talmud.JudgeChallenge
