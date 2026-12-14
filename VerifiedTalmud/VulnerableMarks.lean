import VerifiedTalmud.Catalog

namespace Talmud.VulnerableMarks
open Catalog

/- SOURCE: Bava Metzia 22b:11–12.
MODELING: Compare the two treatments of marks exposed to trampling. Trampled denotes exposure, not actual erasure. Unexposed identifying marks are treated as effective in both. -/

def strictId (p : Person) (marked : Prop) (trampled : Prop) := p=«rabbah-b-nachmani» ∧ marked ∧ ¬trampled

def retained (p : Person) (marked : Prop) := p=rava ∧ marked

theorem announcementDisagreement (marked : Prop) (trampled : Prop) : ¬(strictId «rabbah-b-nachmani» marked trampled ↔ retained rava marked) ↔ marked ∧ trampled := by
  unfold strictId retained at *
  grind

theorem protectedMark (marked : Prop) : strictId «rabbah-b-nachmani» marked False ↔ retained rava marked := by
  unfold strictId retained at *
  grind

end Talmud.VulnerableMarks
