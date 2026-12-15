import VerifiedTalmud.Catalog
/-! 21b:6. Shape 0 is a lion (First Temple), shape 1 a dog (Second Temple), which Rabbi Ḥanina the deputy High Priest saw. The lion refers to the First Temple and the dog to the Second, which Rabbi Ḥanina saw. -/
namespace Talmud.TheFireCrouchedLikeADog
open Catalog

def words : List String := ["רבוצה", "כארי", "והתניא", "א\"ר", "חנינא", "סגן", "הכהנים", "אני", "ראיתיה", "ורבוצה", "ככלב", "לא", "קשיא", "כאן", "במקדש", "ראשון", "כאן", "במקדש", "שני"]

abbrev shape (temple : Nat) : Nat := if temple = 1 then 0 else 1
abbrev witness : Person := «rabbi-hanina-segan-hakohanim»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 4).take 3 = ["חנינא", "סגן", "הכהנים"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 7).take 4 = ["אני", "ראיתיה", "ורבוצה", "ככלב"]) ∧
    (shape 1 = 0 ∧ shape 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 13).take 5 = ["כאן", "במקדש", "ראשון", "כאן", "במקדש"]) ∧
    (witness = «rabbi-hanina-segan-hakohanim» ∧ shape 1 ≠ shape 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFireCrouchedLikeADog
