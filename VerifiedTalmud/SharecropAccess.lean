import VerifiedTalmud.Catalog

namespace Talmud.SharecropAccess
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:3:1–2.
MODELING: Reconstruct the question about access to a share in Ishmael’s case. Test whether ability to sell to a qualified priest or travel to Jerusalem suffices as the sole criterion. Leave the rhetorical question open. -/

def explains (p : Person) (sale travel : Prop) (ruleFn : Prop → Prop) :=
 p=«rabbi-yishmael-b-elisha» ∧ ruleFn sale ∧ ¬ruleFn travel

theorem inadequate (a b : Prop) (f : Prop → Prop) (h : explains «rabbi-yishmael-b-elisha» a b f) : ¬(a ↔ b) := by
  intro k; rw [propext k] at h; unfold explains at h; grind

theorem monotone (a b : Prop) (f : Prop → Prop) (m : (a → b) → f a → f b) (h : explains «rabbi-yishmael-b-elisha» a b f) : a ∧ ¬b := by
  unfold explains at h; grind

end Talmud.SharecropAccess
