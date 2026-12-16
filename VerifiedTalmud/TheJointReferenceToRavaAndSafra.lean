import VerifiedTalmud.Catalog
/-! 132b:16. The opening word introduces Rava and Rav Safra in that order. The second name spans two words including the prefixed conjunction. No further words follow the paired reference on this page. The reader must continue to the next page for the comparison. -/
namespace Talmud.TheJointReferenceToRavaAndSafra
open Catalog

def words : List String := ["והא", "דרבא", "ורב", "ספרא"]

abbrev first108 := (words.drop 1).take 1
abbrev second108 := (words.drop 2).take 2

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["דרבא"]) else
  if p = «rav-safra» then decide ((words.drop 2).take 2 = ["ורב", "ספרא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 0).take 4 = ["והא", "דרבא", "ורב", "ספרא"]) ∧
    (words.take 1 ++ first108 ++ second108 = words ∧ second108.length = first108.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 1).take 1 = ["דרבא"] ∧
     (words.drop 2).take 2 = ["ורב", "ספרא"]) ∧
    (words.length = 4 ∧ words.drop (1 + first108.length + second108.length) = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheJointReferenceToRavaAndSafra
