import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 10b:14-19. Rav and Shmuel supply alternative reconstructions of the Shunammite’s chamber without assignment of the readings to speakers.
MODEL: An open upper floor requires allowing kir to mean roofing. A divided veranda requires allowing aliyat to denote excellence. Treat the other word in each reconstruction literally.
-/
namespace Talmud.ChamberWordAlternatives
open Catalog

def test (v w : Person) (u k m : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ ((u → k) ∧ (¬u → m))

theorem criterion (k m : Prop) :
    (test «rav» «shmuel-(amora)» True k m ∨ test «rav» «shmuel-(amora)» False k m) ↔ k ∨ m := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (k m : Prop) :
    (¬(test «rav» «shmuel-(amora)» True k m ↔ test «rav» «shmuel-(amora)» False k m)) ↔ (k ∨ m) ∧ ¬(k ∧ m) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ChamberWordAlternatives
