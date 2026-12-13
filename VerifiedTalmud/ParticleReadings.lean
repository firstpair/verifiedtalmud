import VerifiedTalmud.Catalog
/-! Kiddushin 57a:1–2. Compare the two renderings of Deut. 6:13
and the two approaches. Use the first attribution to Shimon HaAmasoni.
The alternate attribution is preserved in the source. -/
namespace Talmud.ParticleReadings
open Catalog

def earlier : List String := ["לאת", "ה'", "אלהיך", "תירא"]
def later : List String := ["את", "ה'", "אלהיך", "תירא"]

def answers (p : Person) (adds : Bool) :=
  (p = «shimon-haamasoni» ∧ adds = false) ∨ (p = «rabbi-akiva» ∧ adds = true)
theorem shared : earlier.tail = later.tail ∧ earlier.head? ≠ later.head? := by decide
theorem reading (p : Person) : answers p true ↔ p = «rabbi-akiva» := by simp [answers]
theorem withdrawal (p : Person) : answers p false ↔ p = «shimon-haamasoni» := by simp [answers]
theorem cannotBoth (p : Person) : ¬(answers p true ∧ answers p false) := by
  have : «rabbi-akiva» ≠ «shimon-haamasoni» := by decide
  rw [reading,withdrawal]
  grind
theorem noSharedKey : ¬∃ f : List String → Person,
    answers (f earlier.tail) false ∧ answers (f later.tail) true := by
  rintro ⟨f,h,k⟩
  rw [shared.1] at h
  exact cannotBoth _ ⟨k,h⟩

end Talmud.ParticleReadings
