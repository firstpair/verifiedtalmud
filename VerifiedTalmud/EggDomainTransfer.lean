import VerifiedTalmud.Catalog

namespace Talmud.EggDomainTransfer
open Catalog

/- SOURCE: Beitzah 7a:10–11.
MODELING: Attached eggs under the cited food restriction. Test Yosef's transfer to impurity against Abaye's possible distinction without deciding the later discussion. -/

def bridge (p : Person) (food : Prop) (impure : Prop) := p=«rav-yosef-b-chiyya» ∧ (food → impure)

def exception (p : Person) (food : Prop) (impure : Prop) := p=abaye ∧ food ∧ ¬impure

theorem conflictLocalized (food : Prop) (impure : Prop) : exception abaye food impure ↔ ¬bridge «rav-yosef-b-chiyya» food impure := by
  unfold bridge exception at *
  grind

theorem alternativeUnderPurity (food : Prop) (impure : Prop) : ¬impure → bridge «rav-yosef-b-chiyya» food impure → ∀ b : Prop, exception abaye b impure → ¬(b ↔ food) := by
  unfold bridge exception at *
  grind

end Talmud.EggDomainTransfer
