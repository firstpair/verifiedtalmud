import VerifiedTalmud.Catalog
/-! 58b:5. Rabbi Neḥemya’s explanation begins in the preceding paragraph. Measure eastward from the curtain. A positive outward journey ending at the altar puts the earlier station farther west. The proposed analogy would place him east of the altar when sprinkling. No positive eastward distance from there can bring him back to it. -/
namespace Talmud.ComingOutToTheGoldenAltar
open Catalog

def words : List String := ["תלמוד", "לומר", "ויצא", "אל", "המזבח", "היכן", "היה", "לפנים", "מן", "המזבח"]

abbrev outward968 (start altar : Nat) := start < altar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 2).take 3 = ["ויצא", "אל", "המזבח"]) else
  false

theorem textualCase (x a : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 5 = ["תלמוד", "לומר", "ויצא", "אל", "המזבח"]) ∧
    (outward968 x a ↔ ∃ d : Nat, 0 < d ∧ x + d = a) := by
  refine ⟨by decide, ?_⟩
  unfold outward968
  constructor
  · intro h
    exact ⟨a - x, by omega, by omega⟩
  · rintro ⟨d, hd, he⟩
    omega

theorem consequence (a x : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 5).take 5 = ["היכן", "היה", "לפנים", "מן", "המזבח"]) ∧
    (a < x → ¬ outward968 x a) := by
  refine ⟨by decide, ?_⟩
  unfold outward968
  omega

end Talmud.ComingOutToTheGoldenAltar
