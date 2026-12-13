import VerifiedTalmud.Catalog
/-! 1:2:4. Two transmitted identifications. Compare the words of the glosses without inferring botanical inequivalence. -/
namespace Talmud.GardenLettuce
open Catalog

def firstGloss : List String := ["אַנְטוֹכִין."]
def secondGloss : List String := ["יַסֵּי", "חֲלִי."]

def gloss (p : Person) (s : List String) :=
  (p = «simeon-b-rebbi-avi» ∧ s = firstGloss) ∨ (p = «rebbi-yose-b-rebbu-abun» ∧ s = secondGloss)

theorem fromLength (p : Person) (s : List String) (h : gloss p s) : s.length = 1 ↔ p = «simeon-b-rebbi-avi» := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem unique (p q : Person) (s : List String) (h : gloss p s) (g : gloss q s) : p = q := by
  have ne : firstGloss ≠ secondGloss := by decide
  unfold gloss at h g
  grind

end Talmud.GardenLettuce
