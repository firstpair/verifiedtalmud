import VerifiedTalmud.Catalog
/-! 80a:8–10. The wine container opening sets the wax measure. The board on the hunter’s reed sets the glue measure. Compare purposes without assuming numerical amounts. Distinguish making an opening in the seal from covering the opening with wax. -/
namespace Talmud.SealingAndMakingASmallOpening
open Catalog

def paragraph8 : List String := ["(שעוה", "כדי", "ליתן", "ע\"פ", "נקב", "קטן:", "תנא", "כדי", "ליתן", "ע\"פ", "נקב", "קטן", "של", "יין):"]
def paragraph9 : List String := ["דבק", "כדי", "ליתן", "בראש", "השפשף:", "תנא", "כדי", "ליתן", "בראש", "שפשף", "שבראש", "קנה", "של", "ציידין:"]
def paragraph10 : List String := ["זפת", "וגפרית", "כדי", "לעשות", "כו':", "תנא", "כדי", "לעשות", "נקב", "קטן:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
inductive Material where | wax | glue | tar | sulfur deriving DecidableEq
open Material
inductive TaskKind where | sealWine | coatBoard | makeHole deriving DecidableEq
open TaskKind
abbrev measure : Material → TaskKind | wax => sealWine | glue => coatBoard | _ => makeHole

theorem textualCase  :
    ((words.drop 6).take 8 = ["תנא", "כדי", "ליתן", "ע\"פ", "נקב", "קטן", "של", "יין):"] ∧
     (words.drop 19).take 9 = ["תנא", "כדי", "ליתן", "בראש", "שפשף", "שבראש", "קנה", "של", "ציידין:"]) ∧
    (measure wax = sealWine ∧ measure glue = coatBoard ∧ measure wax ≠ measure glue) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Material) :
    ((words.drop 28).take 2 = ["זפת", "וגפרית"] ∧
     (words.drop 33).take 5 = ["תנא", "כדי", "לעשות", "נקב", "קטן:"]) ∧
    (measure m = makeHole ↔ m = tar ∨ m = sulfur) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SealingAndMakingASmallOpening
