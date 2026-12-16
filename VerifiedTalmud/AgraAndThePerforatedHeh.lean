import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29a:19. The introduction names Agra as Rabbi Abba’s father-in-law. On 29b Rabbi Abba measures the surviving attached leg of the heh against a yod. Only the part still joined to the roof counts. Adding a detached segment could misleadingly bring a short remnant up to the minimum. -/
namespace Talmud.AgraAndThePerforatedHeh
open Catalog

def words : List String := ["אגרא", "חמוה", "דר'", "אבא"]

abbrev fit708 (attached yod : Nat) := yod ≤ attached

def inPassage (p : Person) : Bool :=
  if p = «agra-father-in-law-of-rabbi-abba» then decide ((words.drop 0).take 1 = ["אגרא"]) else
  if p = «rabbi-abba» then decide ((words.drop 3).take 1 = ["אבא"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «agra-father-in-law-of-rabbi-abba» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 4 = ["אגרא", "חמוה", "דר'", "אבא"]) ∧
    (fit708 y y ∧ (0 < y → ¬ fit708 (y - 1) y)) := by
  refine ⟨by decide, ?_⟩
  unfold fit708
  omega

theorem consequence (a d y : Nat) :
    (inPassage «agra-father-in-law-of-rabbi-abba» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 4 = ["אגרא", "חמוה", "דר'", "אבא"]) ∧
    ((¬ fit708 a y ∧ fit708 (a + d) y) ↔ a < y ∧ y - a ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold fit708
  omega

end Talmud.AgraAndThePerforatedHeh
