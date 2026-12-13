import VerifiedTalmud.Catalog

namespace Talmud.AfikomanInference
open Catalog

/- SOURCE: Pesachim 119b:11–12.
MODELING: Flags indicate prohibition after each food. The reply treats the matza case as obvious, using the lamb case as the stronger-taste extension. -/

def shmuel (p : Person) (afterMatza : Prop) := p=«shmuel-(amora)» ∧ afterMatza

def literal (afterLamb : Prop) := afterLamb

def exclusion (afterMatza : Prop) (afterLamb : Prop) := afterLamb ∧ ¬afterMatza

theorem necessaryExtraInference (afterMatza : Prop) (afterLamb : Prop) : literal afterLamb → (¬shmuel «shmuel-(amora)» afterMatza ↔ exclusion afterMatza afterLamb) := by
  unfold shmuel literal exclusion at *
  grind

theorem replyModel  : literal True ∧ shmuel «shmuel-(amora)» True ∧ ¬exclusion True True := by
  unfold shmuel literal exclusion at *
  grind

end Talmud.AfikomanInference
