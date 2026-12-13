import VerifiedTalmud.Catalog

namespace Talmud.LoosenedThreads
open Catalog
set_option autoImplicit false

def risk (p : Person) (d : Nat) (l f : Prop) := p=«rav-nachman-b-yaakov» ∧ (l ∧ f ∧ 4≤d)

theorem lastStep (d : Nat) (l f : Prop) : (¬risk «rav-nachman-b-yaakov» d l f ∧ risk «rav-nachman-b-yaakov» (d+1) l f) ↔ d=3 ∧ l ∧ f := by
  unfold risk at *
  grind

theorem separate (d : Nat) (l f : Prop) (x : risk «rav-nachman-b-yaakov» d l f) : risk «rav-nachman-b-yaakov» (d+1) l f ∧ ¬risk «rav-nachman-b-yaakov» (d+1) False f ∧ ¬risk «rav-nachman-b-yaakov» (d+1) l False := by
  unfold risk at *
  grind

end Talmud.LoosenedThreads
