import VerifiedTalmud.Catalog

namespace Talmud.InnTimeline
open Catalog
set_option autoImplicit false

/- Compare two ways of dating the beginning of the account. -/
def spontaneous (report : Person) (cry question answer : Nat) :=
  report = «abba-b-rav-minyumi-b-hiyya» ∧ min cry answer < question

theorem replied (c q a : Nat) (afterQuestion : q ≤ a) :
    spontaneous «abba-b-rav-minyumi-b-hiyya» c q a ↔ c < q := by
  simp [spontaneous]
  omega

theorem missing_marker (q a : Nat) (h : 0 < q) (later : q < a) :
    ∃ c d, spontaneous «abba-b-rav-minyumi-b-hiyya» c q a ∧
     ¬spontaneous «abba-b-rav-minyumi-b-hiyya» d q a ∧ c < a ∧ d < a := by
  refine ⟨q-1,q,?_⟩
  simp [spontaneous]
  omega

end Talmud.InnTimeline
