import VerifiedTalmud.Catalog

namespace Talmud.FeedRemoval
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 20:4:1–2.
MODELING: Follow the original יוסה for the cleanup permission, with the English Dosa reading distinct. Compare cleanup with transfer of fodder between animals of one kind. -/

def allowed (p : Person) (cleaning transfer : Prop) := (p=«rabbi-yose-b-chalafta» ∧ cleaning) ∨ transfer

theorem gap (a b : Prop) : allowed «rabbi-yose-b-chalafta» a b ∧ ¬b ↔ a ∧ ¬b := by
  unfold allowed at *
  grind

theorem agree (a b : Prop) : (allowed «rabbi-yose-b-chalafta» a b ↔ b) ↔ (a → b) := by
  unfold allowed at *
  grind

end Talmud.FeedRemoval
