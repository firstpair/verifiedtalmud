import VerifiedTalmud.Catalog
/-! 60a:11. Assume the two reported groups are disjoint. Express a strict majority without rounding. Use natural counts and the strict comparison in Rabbi Elai’s account. The bound concerns the two groups alone. -/
namespace Talmud.TheCrowdInTheCave
open Catalog

def words : List String := ["רבי", "אילעאי", "בן", "אלעזר", "אומר", "במערה", "היו", "יושבין", "ושמעו", "קול", "מעל", "גבי", "המערה", "כסבורין", "היו", "שבאו", "עליהם", "אויבים", "דחקו", "זה", "בזה", "והרגו", "זה", "את", "זה", "יותר", "ממה", "שהרגו", "בהן", "אויבים"]

abbrev total (crowd enemy : Nat) := crowd + enemy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 0).take 4 = ["רבי", "אילעאי", "בן", "אלעזר"]) else
  false

theorem textualCase (crowd enemy : Nat) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 18).take 12 = ["דחקו", "זה", "בזה", "והרגו", "זה", "את", "זה", "יותר", "ממה", "שהרגו", "בהן", "אויבים"]) ∧
    (enemy < crowd ↔ total crowd enemy < 2 * crowd) := by
  refine ⟨by decide, ?_⟩
  unfold total; omega

theorem consequence (crowd enemy : Nat) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 25).take 5 = ["יותר", "ממה", "שהרגו", "בהן", "אויבים"]) ∧
    (enemy < crowd → 2 * enemy + 1 ≤ total crowd enemy) := by
  refine ⟨by decide, ?_⟩
  unfold total; omega

end Talmud.TheCrowdInTheCave
