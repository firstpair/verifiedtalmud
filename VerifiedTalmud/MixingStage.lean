import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 74b:11. Rabbi Judah HaNasi places mixing after baking the loaves. The Sages require mixing at the flour stage.
MODEL: Use distinct times for mixing and baking, excluding wafers.
-/
namespace Talmud.MixingStage
open Catalog

def test (v : Person) (bake mix : Nat) := v=«rabi» ∧ bake<mix

theorem partition (b m : Nat) (h : b≠m) :
    (test «rabi» b m ∨ m<b) ∧ ¬(test «rabi» b m ∧ m<b) := by
  simp [test] at * <;> omega

theorem switch (b m k : Nat) (h : test «rabi» b m) :
    m<b+k ↔ m-b<k := by
  simp [test] at * <;> omega

end Talmud.MixingStage
