import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 2:2:1. Judah prefers the best even where no priest is present. The anonymous rule switches to durability.
MODEL: A candidate of the right species may satisfy both criteria. Decisions concern preferred selection only.
-/
namespace Talmud.DurableChoice
open Catalog

def select (v : Option Person) (present best lasting : Prop) :=
  if v = some «rabbi-yehudah-b-ilai» then best
  else (present → best) ∧ (¬present → lasting)

theorem mismatch (p b l : Prop) :
    (select (some «rabbi-yehudah-b-ilai») p b l ∧ ¬select none p b l) ↔ ¬p ∧ b ∧ ¬l := by
  simp [select]; grind

theorem stable (b l : Prop) :
    (∀ p, select (some «rabbi-yehudah-b-ilai») p b l ↔ select none p b l) ↔ (b ↔ l) := by
  simp [select]
  constructor
  · intro h; simpa using h False
  · intro h p; grind

end Talmud.DurableChoice
