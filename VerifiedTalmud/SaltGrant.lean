import VerifiedTalmud.Catalog

namespace Talmud.SaltGrant
open Catalog

/- SOURCE: Menachot 21b:7.
MODELING: Ravina's objection assumes the ordinary grant and an argument from Israel to priests for salting offerings. Test necessity rather than sufficiency of a decree. -/

def grant (israel : Prop) (priest : Prop) := israel ∧ (israel → priest)

def necessity (priest : Prop) (decree : Prop) := priest → decree

theorem redundancyTest (israel : Prop) (priest : Prop) (decree : Prop) : grant israel priest → (necessity priest decree ↔ decree) := by
  unfold grant necessity at *
  grind

theorem hiddenException (israel : Prop) (priest : Prop) (decree : Prop) : israel → ¬decree → necessity priest decree → ¬(israel → priest) := by
  unfold necessity at *
  grind

end Talmud.SaltGrant
