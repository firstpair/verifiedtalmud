import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 7:6:1. Akiva reads the vintage clause as fixing time, Eliezer as requiring an actual vintage.
MODEL: Hold gleanings present and isolate the vintage condition. Use the later explicit spelling אליעזר and the English for the first speaker.
-/
namespace Talmud.GleaningClock
open Catalog

def available (v : Person) (season vintage : Prop) :=
  season ∧ (v=«rabbi-akiva» ∨ vintage)

theorem conflict (s v : Prop) :
    (available «rabbi-akiva» s v ∧ ¬available «rabbi-eliezer-b-hyrcanus» s v) ↔ s ∧ ¬v := by
  simp [available,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»] <;> grind

theorem family (s v : Nat → Prop) :
    (∀ i, available «rabbi-akiva» (s i) (v i) ↔
      available «rabbi-eliezer-b-hyrcanus» (s i) (v i)) ↔ ∀ i, s i → v i := by
  simp [available,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»] <;> grind

end Talmud.GleaningClock
