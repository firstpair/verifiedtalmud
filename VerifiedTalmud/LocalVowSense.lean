import VerifiedTalmud.Catalog
/-! Jerusalem Nedarim 2:4:1,4. Formalize the regional defaults
of the sages. The final explanation by Rabbi Yose in the name of Rabbi
Ila takes familiarity with the ban of Achan as the relevant difference.
These are unqualified expressions only. -/
namespace Talmud.LocalVowSense
open Catalog

inductive Region where | judah | galilee
inductive Word where | contribution | ban
open Region Word
def restricted (r : Region) (w : Word) :=
  (r = Region.judah ∧ w = contribution) ∨ (r = galilee ∧ w = ban)
def familiar (r : Region) (p : Person) := p = «achan» ∧ r = galilee
theorem explanation (r : Region) : restricted r ban ↔ familiar r «achan» := by
  cases r <;> simp [restricted,familiar]
theorem contrast (r : Region) : restricted r contribution ↔ ¬familiar r «achan» := by
  cases r <;> simp [restricted,familiar]
theorem recover (r : Region) (w : Word) (h : familiar r «achan») :
    restricted r w ↔ w = ban := by
  rw [h.2]
  simp [restricted]
theorem noGlobal (p : Word → Prop) :
    ¬∀ r w, restricted r w ↔ p w := by
  intro h
  have b := (h galilee ban).mp ((explanation _).mpr ⟨rfl,rfl⟩)
  have j := (explanation _).mp ((h Region.judah ban).mpr b)
  cases j.2

end Talmud.LocalVowSense
