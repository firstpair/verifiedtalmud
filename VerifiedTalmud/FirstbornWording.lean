import VerifiedTalmud.Catalog
/-! 126b:9. Distinguish the possible readings of the two declarations from the actual birth order. -/
namespace Talmud.FirstbornWording
open Catalog

def possessive : List String := ["בני", "בכורי", "הוא"]
def bare : List String := ["בכור", "הוא"]

inductive Side where | father | mother deriving DecidableEq
def readings (p : Person) (w : List String) : List Side :=
  if p ≠ «rav-yosef-b-chiyya» then [] else match w with
  | ["בני","בכורי","הוא"] => [.father]
  | ["בכור","הוא"] => [.father,.mother]
  | _ => []
def proves (p : Person) (w : List String) :=
  readings p w ≠ [] ∧ ∀ s ∈ readings p w, s = .father
theorem contrast : proves «rav-yosef-b-chiyya» possessive ∧ ¬ proves «rav-yosef-b-chiyya» bare := by
  simp [proves,readings,possessive,bare]
theorem ambiguity (s : Side) : (s ∈ readings «rav-yosef-b-chiyya» bare ∧ s ∉ readings «rav-yosef-b-chiyya» possessive) ↔ s = .mother := by
  cases s <;> decide
theorem notExcluded : Side.father ∈ readings «rav-yosef-b-chiyya» bare ∧ ¬ proves «rav-yosef-b-chiyya» bare := by
  exact ⟨by decide,contrast.2⟩

end Talmud.FirstbornWording
