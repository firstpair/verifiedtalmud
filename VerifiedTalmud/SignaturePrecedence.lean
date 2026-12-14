import VerifiedTalmud.Catalog

namespace Talmud.SignaturePrecedence
open Catalog

/- SOURCE: Bava Batra 167a:7.
MODELING: Model Rava’s inference from the apparent signature order, assuming positions faithfully preserve signing order for genuine documents. Resemblance alone is an observation. -/

def habit (p : Person) (position : Nat) (other : Nat) (genuine : Prop) := p=rava ∧ (genuine → other<position)

theorem conflictOutweighsAppearance (position : Nat) (other : Nat) (resembles : Prop) (genuine : Prop) : habit rava position other genuine → resembles → position<other → ¬genuine := by
  unfold habit at *
  grind

theorem orderInsufficient (position : Nat) (other : Nat) : other<position → habit rava position other True ∧ habit rava position other False := by
  unfold habit at *
  grind

end Talmud.SignaturePrecedence
