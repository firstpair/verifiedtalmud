import VerifiedTalmud.Catalog

namespace Talmud.LiquidLoss
open Catalog
set_option autoImplicit false

def fluid (p : Person) (w a l : Prop) := p=«rabbi-shimon-b-lakish» ∧ (a ∧ (w ↔ l))

theorem loss (w a l : Prop) (x : fluid «rabbi-shimon-b-lakish» w a l) (y : ¬l) : a ∧ ¬w ∧ ¬(a → l) := by
  unfold fluid at *
  grind

theorem switch (w a l : Prop) (x : fluid «rabbi-shimon-b-lakish» w a l) : fluid «rabbi-shimon-b-lakish» (¬w) a (¬l) ∧ ¬fluid «rabbi-shimon-b-lakish» (¬w) a l := by
  unfold fluid at *
  grind

end Talmud.LiquidLoss
