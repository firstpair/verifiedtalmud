import VerifiedTalmud.Catalog

namespace Talmud.PrayerAuthor
open Catalog

/- SOURCE: Berakhot 29a:2–4.
MODELING: Rav’s rule for a mistaken prayer leader and the proposed exception for the author. Model the initial answer before further objections. -/

def usual (p : Person) (special : Prop) (remove : Prop) := p=rav ∧ (remove ↔ special)

def revised (special : Prop) (author : Prop) (remove : Prop) := remove ↔ special ∧ ¬author

theorem pointOfTension (special : Prop) (author : Prop) (remove : Prop) : ¬(usual rav special remove ↔ revised special author remove) ↔ special ∧ author := by
  unfold usual revised at *
  grind

theorem inferenceFromRetention (special : Prop) (author : Prop) (remove : Prop) : special → revised special author remove → ¬remove → author ∧ ¬usual rav special remove := by
  unfold usual revised at *
  grind

end Talmud.PrayerAuthor
