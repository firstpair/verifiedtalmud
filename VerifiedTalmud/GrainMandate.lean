import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 102b:1-5. Rabbi Yoḥanan assigns the conflicting accounts to different authorities. Rabbi Elazar reconciles both within Rabbi Meir by purpose.
MODEL: Compare readings of Rabbi Meir only after a deviation. Record the principal’s part of a gain of twice the input. Assume equal shares on the shared reading. English initially supplies a profit motive which the later explanation varies.
-/
namespace Talmud.GrainMandate
open Catalog

def principal (reader : Person) (trade : Bool) (halfGain : Nat) :=
  if reader=«rabbi-elazar-b-pedat» ∧ trade=true then halfGain else 0

theorem separator (t : Bool) (g : Nat) :
    principal «rabbi-yochanan-b-napacha» t g ≠ principal «rabbi-elazar-b-pedat» t g ↔ t=true ∧ 0<g := by
  cases t <;> simp [principal,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] <;> omega

theorem twoPurchases (t u : Bool) (p q : Nat) (h : p>0) (k : q>0) :
    principal «rabbi-elazar-b-pedat» t p + principal «rabbi-elazar-b-pedat» u q=p+q ↔ t=true ∧ u=true := by
  cases t <;> cases u <;> simp [principal] <;> omega

end Talmud.GrainMandate
