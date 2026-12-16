import VerifiedTalmud.Catalog
/-! 31a:21–22. The first inference depends on previous practice and the second on orientation. Holding the direction fixed leaves the question of prior practice open. Require both features of the example drawn from Daniel. The earlier practice alone does not specify the direction. -/
namespace Talmud.TwoRejectedPossibilitiesInDanielsPrayer
open Catalog

def paragraph21 : List String := ["יכול", "משבא", "לגולה", "הוחלה", "כבר", "נאמר", "(דניאל", "ו,", "יא)", "די", "הוא", "עבד", "מן", "קדמת", "דנא"]
def paragraph22 : List String := ["יכול", "יתפלל", "אדם", "לכל", "רוח", "שירצה", "ת\"ל", "(דניאל", "ו,", "יא)", "(לקבל)", "[נגד]", "ירושלם"]

def words : List String := paragraph21 ++ paragraph22
abbrev matches108 (prior towardJerusalem : Bool) := prior && towardJerusalem

def inPassage (p : Person) : Bool :=
  if p = «daniel» then decide ((words.drop 6).take 1 = ["(דניאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «daniel» = true ∧
     (words.drop 0).take 4 = ["יכול", "משבא", "לגולה", "הוחלה"] ∧
     (words.drop 9).take 6 = ["די", "הוא", "עבד", "מן", "קדמת", "דנא"] ∧
     (words.drop 15).take 6 = ["יכול", "יתפלל", "אדם", "לכל", "רוח", "שירצה"] ∧
     (words.drop 26).take 2 = ["[נגד]", "ירושלם"]) ∧
    (matches108 p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (j : Bool) :
    (inPassage «daniel» = true ∧
     (words.drop 9).take 6 = ["די", "הוא", "עבד", "מן", "קדמת", "דנא"] ∧
     (words.drop 15).take 6 = ["יכול", "יתפלל", "אדם", "לכל", "רוח", "שירצה"] ∧
     (words.drop 26).take 2 = ["[נגד]", "ירושלם"]) ∧
    (matches108 true j = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TwoRejectedPossibilitiesInDanielsPrayer
