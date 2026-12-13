import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 11:4:1. Rabbi Akiva relates public notice to festival assembly and Rabbi Yehuda describes written dispatch to all places.
MODEL: Compare communication coverage alone. For two communities represent assembly attendance and local receipt independently, without assuming either ensures assent.
-/
namespace Talmud.FestivalPublicity
open Catalog

def test (v : Person) (a b x y : Prop) := v=«rabbi-akiva» ∧ a ∧ b ∨ v=«rabbi-yehudah-b-ilai» ∧ x ∧ y

theorem criterion (a b x y : Prop) (h : a → x) (k : b → y) :
    test «rabbi-akiva» a b x y → test «rabbi-yehudah-b-ilai» a b x y := by
  simp [test,«rabbi-akiva»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (a b x y : Prop) :
    test «rabbi-yehudah-b-ilai» a b x y ∧ ¬test «rabbi-akiva» a b x y ↔ x ∧ y ∧ (¬a ∨ ¬b) := by
  simp [test,«rabbi-akiva»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.FestivalPublicity
