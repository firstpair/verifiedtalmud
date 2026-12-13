import VerifiedTalmud.Catalog
/-! SOURCE Berakhot 54b:3. MODELING Resolve the two uses of ish by their associated actions and the two supplied readings. -/
namespace Talmud.StonesAndMen
open Catalog

def held : List String := ["עמדו", "על", "גב", "איש", "זה", "משה"]
def fallen : List String := ["ירדו", "על", "גב", "איש", "זה", "יהושע"]

def gloss (p : Person) (words : List String) :=
  p = «moses» ∧ words = held ∨ p = «joshua» ∧ words = fallen
theorem common (p : Person) (w : List String) (h : gloss p w) :
    (w.drop 1).take 3 = ["על","גב","איש"] := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem action (p : Person) (w : List String) (h : gloss p w) :
    (w.head? = some "עמדו" ↔ p = «moses») ∧ (w.head? = some "ירדו" ↔ p = «joshua») := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem ambiguity : gloss «moses» held ∧ gloss «joshua» fallen ∧ «moses» ≠ «joshua» ∧
    (held.drop 1).take 3 = (fallen.drop 1).take 3 := by unfold gloss; decide

end Talmud.StonesAndMen
