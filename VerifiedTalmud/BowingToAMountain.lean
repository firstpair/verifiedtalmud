import VerifiedTalmud.Catalog
/-! 46a:21. Rami bar Ḥama. Stones of a worshipped mountain. -/
namespace Talmud.BowingToAMountain
open Catalog

def words : List String := ["בעי", "רמי", "בר", "חמא", "המשתחוה", "להר", "אבניו", "מהו", "למזבח"]

abbrev asked4156 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 4 = ["בעי", "רמי", "בר", "חמא"]) ∧
    (asked4156 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 4).take 5 = ["המשתחוה", "להר", "אבניו", "מהו", "למזבח"]) ∧
    (asked4156 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BowingToAMountain
