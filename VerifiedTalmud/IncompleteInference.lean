import VerifiedTalmud.Catalog

namespace Talmud.IncompleteInference
open Catalog

/- SOURCE: Pesachim 81a:14–15.
MODELING: Rabbah begins an a fortiori argument at the end of the page. Treat transfer from the stricter case to the communal case as an explicit hypothesis, without claiming acceptance of the inference. -/

def incompleteInference (p : Person) (deepStrict : Prop) (knownCommunity : Prop) (transfer : Prop) (deepCommunity : Prop) := p=«rabbah-b-nachmani» ∧ ((transfer → deepStrict → knownCommunity → deepCommunity))

theorem criterion (transfer : Prop) : incompleteInference «rabbah-b-nachmani» True True transfer False ↔ ¬transfer := by
  unfold incompleteInference at *
  grind

theorem consequence : incompleteInference «rabbah-b-nachmani» True True False False ∧ incompleteInference «rabbah-b-nachmani» True True False True := by
  unfold incompleteInference at *
  grind

end Talmud.IncompleteInference
