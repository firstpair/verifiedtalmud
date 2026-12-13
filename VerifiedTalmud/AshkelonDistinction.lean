import VerifiedTalmud.Catalog

namespace Talmud.AshkelonDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 6:1:10.
MODELING: Read the hesitation reported for Ishmael son of Yose as refusal to infer tithe exemption under possible scriptural obligation. Exempt denotes authorization to declare exemption. -/

def hesitation (p : Person) (possible : Prop) (exempt : Prop) := p=«rabbi-yishmael-b-yose» ∧ (possible → ¬exempt)

def extension (airPure : Prop) (exempt : Prop) := airPure → exempt

theorem independence (airPure : Prop) (possible : Prop) (exempt : Prop) : hesitation «rabbi-yishmael-b-yose» possible exempt → airPure → possible → ¬extension airPure exempt := by
  unfold hesitation extension at *
  grind

theorem costOfExtension (airPure : Prop) (possible : Prop) (exempt : Prop) : extension airPure exempt → hesitation «rabbi-yishmael-b-yose» possible exempt → airPure → ¬possible ∧ exempt := by
  unfold hesitation extension at *
  grind

end Talmud.AshkelonDistinction
