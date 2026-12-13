import VerifiedTalmud.Catalog
/-! Bava Batra 16a:9. Rabbi Levi’s paired motives. Interpret
the target of Peninnah’s provocation as Hannah, and of the accusation
as Job. This models the reading of intention, not a justification of harm. -/
namespace Talmud.MotivesCompared
open Catalog

def motive : List String := ["א\"ר", "לוי", "שטן", "ופנינה", "לשם", "שמים", "נתכוונו"]

inductive Agent where | adversary | person (p : Person)
def intention (a : Agent) (target : Person) :=
  (a = .adversary ∧ target = «job-of-uz») ∨ (a = .person «peninnah» ∧ target = «hannah»)
def heavenly (a : Agent) := ∃ p, intention a p
theorem hannahTarget (a : Agent) : intention a «hannah» ↔ a = .person «peninnah» := by
  simp [intention, show «hannah» ≠ «job-of-uz» by decide]
theorem common : heavenly (.person «peninnah») ∧ heavenly .adversary :=
  ⟨⟨«hannah»,(hannahTarget _).mpr rfl⟩,⟨«job-of-uz»,.inl ⟨rfl,rfl⟩⟩⟩
theorem targets (p q : Person) (h : intention (.person «peninnah») p)
    (k : intention .adversary q) : p ≠ q := by
  have : «hannah» ≠ «job-of-uz» := by decide
  unfold intention at *
  grind
theorem insufficient : ¬∀ a, heavenly a → intention a «hannah» := by
  intro h
  have := (hannahTarget _).mp (h _ common.2)
  contradiction

end Talmud.MotivesCompared
