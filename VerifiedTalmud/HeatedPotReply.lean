import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 37a:12-14. Ulla answers for Reish Lakish by distinguishing prior heating from prior attachment. Rabbi Yoḥanan includes pot preparation generally.
MODEL: Compare the obligation in the specified cakes only. Treat heating and attachment as distinct times. The objection to the reply remains.
-/
namespace Talmud.HeatedPotReply
open Catalog

def test (v : Person) (advocate : Person) (heat attach : Nat) := v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish» ∧ advocate=«ulla» ∧ heat<attach

theorem criterion (h a : Nat) (q : h≠a) :
    test «rabbi-yochanan-b-napacha» «ulla» h a ∧ ¬test «rabbi-shimon-b-lakish» «ulla» h a ↔ a<h := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«ulla»] at * <;> grind

theorem boundary (h a k : Nat) (q : test «rabbi-shimon-b-lakish» «ulla» h a) :
    test «rabbi-shimon-b-lakish» «ulla» (h+k) a ↔ k<a-h := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,«ulla»] at * <;> grind

end Talmud.HeatedPotReply
