import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 72a:7-8. Rav Ḥisda takes the case to Rav Huna. The cited rule combines unloading and fixing the price before measurement.
MODEL: Model when neither party may retract after entry into the buyer’s house. Treat the two times as distinct in applications.
-/
namespace Talmud.UnloadingAndPrice
open Catalog

def test (v : Person) (questioner : Person) (unloaded : Prop) (price measure : Nat) := v=«rav-huna» ∧ questioner=«rav-chisda» ∧ unloaded ∧ price<measure

theorem criterion (u p : Prop) (a m : Nat) :
    test «rav-huna» «rav-chisda» u a m ∧ ¬test «rav-huna» «rav-chisda» p a m ↔ u ∧ ¬p ∧ a<m := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (a m k : Nat) (u : Prop) (h : test «rav-huna» «rav-chisda» u a m) :
    test «rav-huna» «rav-chisda» u (a+k) m ↔ k<m-a := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.UnloadingAndPrice
