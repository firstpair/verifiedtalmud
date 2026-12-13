import VerifiedTalmud.Catalog

namespace Talmud.UncertainAcquisition
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 3:5:1–2.
MODELING: Keep Shimon’s two possible maamar outcomes open. Use the printed first and second labels. Require a permission to be supported in every surviving branch. -/

def safe (p : Person) (first acquires fails : Prop) := p=«shimon-bar-yochai» ∧ (acquires ∨ fails) ∧ (fails → ¬first)

theorem openCase (f : Prop) : safe «shimon-bar-yochai» f True True ↔ ¬f := by
  unfold safe at *
  grind

theorem firstCase (a b : Prop) : safe «shimon-bar-yochai» True a b ↔ a ∧ ¬b := by
  unfold safe at *
  grind

end Talmud.UncertainAcquisition
