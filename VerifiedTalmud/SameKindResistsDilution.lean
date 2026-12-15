import VerifiedTalmud.Catalog
/-! 82a:1. Model Rabbi Yehuda’s exception to an arbitrary numerical threshold. Survival means retaining prohibited status. Test the cutoff itself against the same-kind exception without assigning a threshold to other mixtures. -/
namespace Talmud.SameKindResistsDilution
open Catalog

def words : List String := ["רבי", "יהודה", "לטעמיה", "דאמר", "מין", "במינו", "לא", "בטיל"]

abbrev survives (same : Bool) (others threshold : Nat) : Prop := same = true ∨ others < threshold

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (count cutoff : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["רבי", "יהודה", "לטעמיה", "דאמר", "מין", "במינו", "לא", "בטיל"]) ∧
    (survives true count cutoff) := by
  refine ⟨by decide, ?_⟩
  exact Or.inl rfl

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["מין", "במינו", "לא", "בטיל"]) ∧
    (¬ ∃ cutoff : Nat, ∀ n : Nat, cutoff ≤ n → ¬ survives true n cutoff) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨k,h⟩; exact h k (Nat.le_refl k) (Or.inl rfl)

end Talmud.SameKindResistsDilution
