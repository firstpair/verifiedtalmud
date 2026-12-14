import VerifiedTalmud.Catalog

namespace Talmud.IngotOathConsequence
open Catalog
set_option autoImplicit false

def liability (p : Person) (w a o s d : Prop) := p=«rabbi-abba» ∧ ((w → o) ∧ (a → ¬s) ∧ (o → ¬s → d))

theorem payment (w a o s d : Prop) (x : liability «rabbi-abba» w a o s d) (k : w ∧ a) : d ∧ o ∧ ¬s := by
  unfold liability at *
  grind

theorem sensitive (o s d : Prop) (x : liability «rabbi-abba» True True o s d) : liability «rabbi-abba» False True False False False ∧ ¬(liability «rabbi-abba» True True o s False) ∧ d := by
  unfold liability at *
  grind

end Talmud.IngotOathConsequence
