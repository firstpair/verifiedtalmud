import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:7:4. Zeira answers the analogy to a firstborn. On Judah’s rule a father alive at the relevant succession blocks a later claim through this route.
MODEL: Distinguish a fixed test at succession from a hypothetical retest at a later date, assuming a qualifying marriage.
-/
namespace Talmud.MissedSuccession
open Catalog

def inherits (v : Person) (death opening review : Nat) :=
  death ≤ if v=«rabbi-yehudah-b-ilai» then opening else review

theorem disagreement (d o r : Nat) :
    (d≤r ∧ ¬inherits «rabbi-yehudah-b-ilai» d o r) ↔ o<d ∧ d≤r := by
  simp [inherits]; omega

theorem permanence (d o : Nat) :
    (∃ r, o≤r ∧ inherits «rabbi-yehudah-b-ilai» d o r) ↔ d≤o := by
  simp [inherits]
  exact fun _ => ⟨o,Nat.le_refl o⟩

theorem ambiguity (o r : Nat) (h : o<r) :
    ∃ d e, d≤r ∧ e≤r ∧ inherits «rabbi-yehudah-b-ilai» d o r ∧
      ¬ inherits «rabbi-yehudah-b-ilai» e o r := by
  exact ⟨o,r,by omega,by omega,by simp [inherits],by simp [inherits,h]⟩

end Talmud.MissedSuccession
