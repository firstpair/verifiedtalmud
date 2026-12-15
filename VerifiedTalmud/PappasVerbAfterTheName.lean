import VerifiedTalmud.Catalog
/-! 110b:9. Rav Pappa’s name comes first. The predicate of his teaching lies beyond the cited fragment. Reordering produces the verb-first form attested in Sukkah 50b while preserving the order of the name. -/
namespace Talmud.PappasVerbAfterTheName
open Catalog

def words : List String := ["רב", "פפא", "אמר"]

abbrev subject := words.take 2

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["רב", "פפא", "אמר"]) ∧
    (subject = ["רב","פפא"] ∧ words.drop 2 = ["אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 2 = ["רב", "פפא"]) ∧
    (words.drop 2 ++ subject = ["אמר","רב","פפא"] ∧ ((words.drop 2 ++ subject).drop 1) = subject) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasVerbAfterTheName
