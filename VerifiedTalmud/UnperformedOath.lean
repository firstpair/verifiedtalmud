import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 3b:4-5. Yoḥanan and Reish Lakish cite different obstacles in an unfulfilled oath to eat that day.
MODEL: Isolate absence of an act and lack of definite forewarning as separate objections. Passing a test is not sufficient for liability.
-/
namespace Talmud.UnperformedOath
open Catalog

def blocks (v : Person) (act definite : Prop) :=
  if v=«rabbi-yochanan-b-napacha» then ¬act else ¬definite

theorem agreement (a w : Prop) :
    (blocks «rabbi-yochanan-b-napacha» a w ↔ blocks «rabbi-shimon-b-lakish» a w) ↔ (a ↔ w) := by
  simp [blocks,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] <;> grind

theorem notInterchangeable :
    ∃ a w, blocks «rabbi-yochanan-b-napacha» a w ∧ ¬blocks «rabbi-shimon-b-lakish» a w := by
  exact ⟨False,True,by simp [blocks,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]⟩

end Talmud.UnperformedOath
