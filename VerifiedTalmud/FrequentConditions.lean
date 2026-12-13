import VerifiedTalmud.Catalog

namespace Talmud.FrequentConditions
open Catalog
set_option autoImplicit false

def decree (p : Person) (f m e : Prop) := p=«rav-nachman-b-yaakov» ∧ ((e ↔ f) ∧ (m → ¬f))

theorem scope (f m e : Prop) (x : decree «rav-nachman-b-yaakov» f m e) : (e → ¬m) ∧ (m → ¬e) := by
  unfold decree at *
  grind

theorem contrast (f m : Prop) (a v g : Prop) (x : decree «rav-nachman-b-yaakov» f m g) (y : decree «rav-nachman-b-yaakov» a False v) (q : m) : (¬(g ↔ v) ↔ a) := by
  unfold decree at *
  grind

end Talmud.FrequentConditions
