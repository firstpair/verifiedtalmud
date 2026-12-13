import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 42b:1-4. The response to Rabbi Akiva’s objection can also explain Rabbi Eliezer’s exemption.
MODEL: Model the recoverable amount in the suggested prior-salvage scenario only. A body-only payment is limited by the lesser of claim and realizable value before the verse. The proposed exclusion then overrides it for either reading.
-/
namespace Talmud.BodyValueObjection
open Catalog

def test (v : Person) (e : Prop) (x y p : Nat) := (v=«rabbi-akiva» ∨ v=«rabbi-eliezer-b-hyrcanus») ∧ (e → p=0) ∧ (¬e → p=min x y)

theorem criterion (x y : Nat) :
    ¬test «rabbi-akiva» False x y 0 ↔ 0<x ∧ 0<y := by
  simp [test,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (x y p : Nat) (q : test «rabbi-eliezer-b-hyrcanus» False x y p) :
    test «rabbi-akiva» True x y p ↔ x=0 ∨ y=0 := by
  simp [test, «rabbi-akiva», «rabbi-eliezer-b-hyrcanus»] at * <;> omega

end Talmud.BodyValueObjection
