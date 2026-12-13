import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:1:1-2. Resh Lakish identifies the exemption with Akiva. Yoḥanan argues that the Sages also agree because seedlings are unfinished.
MODEL: Compare the proposed scope of agreement about seedlings with wheat at the stage mentioned. Treat attribution to Akiva alone as a restrictive reading.
-/
namespace Talmud.SeedlingConsensus
open Catalog

def test (v : Person) (seedling akiva : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (seedling ∨ akiva) ∨ v=«rabbi-shimon-b-lakish» ∧ akiva

theorem criterion (s a : Prop) :
    test «rabbi-yochanan-b-napacha» s a ∧ ¬test «rabbi-shimon-b-lakish» s a ↔ s ∧ ¬a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (s a : Prop) :
    test «rabbi-shimon-b-lakish» s a ↔ test «rabbi-yochanan-b-napacha» s a ∧ test «rabbi-yochanan-b-napacha» False a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.SeedlingConsensus
