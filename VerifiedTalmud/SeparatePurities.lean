import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 27b:13-14. Rabbi Yoḥanan reports Rabbi Shimon’s concession concerning the mother despite the house ruling.
MODEL: The house’s purity is context supplied in the English, distinguished from the explicit childbirth concession.
-/
namespace Talmud.SeparatePurities
open Catalog

def test (v : Person) (authority : Person) (house mother : Prop) := v=«rabbi-yochanan-b-napacha» ∧ authority=«shimon-bar-yochai» ∧ ¬house ∧ mother

theorem counter (h m : Prop) (p : test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» h m) :
    ¬(m → h) ∧ (h → m) := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

theorem incompatibility (h m : Prop) :
    ¬test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» h m ↔ (m → h) := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

end Talmud.SeparatePurities
