import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 34b:5-6. Judah initially calls for joining the four hides and Yose does not. Rava reads the concession as a retraction.
MODEL: Track the requirement to join, not validity after the fact. Restrict to one or four hides in one compartment.
-/
namespace Talmud.JoinedHides
open Catalog

def required (v : Person) (four later : Prop) :=
  v=«rabbi-yehudah-b-ilai» ∧ four ∧ ¬later

theorem gap (f l : Prop) :
    ¬(required «rabbi-yehudah-b-ilai» f l ↔ required «rabbi-yose-b-chalafta» f l) ↔ f ∧ ¬l := by
  simp [required,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] <;> grind

theorem date (l : Prop) :
    (∀ f, required «rabbi-yehudah-b-ilai» f l ↔ required «rabbi-yose-b-chalafta» f l) ↔ l := by
  constructor
  · intro h; simpa [required,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] using h True
  · intro h f; simp [required,h]

end Talmud.JoinedHides
