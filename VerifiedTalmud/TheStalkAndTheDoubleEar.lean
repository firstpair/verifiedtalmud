import VerifiedTalmud.Catalog
/-! 5a:8. Use spans for both lengths. The report attributed to Rav Ḥisda or alternatively to a baraita gives the ear twice the length of the stalk. The aligned explanation describes an ordinary stalk as three or four times the ear. The reported measurements exclude both possibilities. -/
namespace Talmud.TheStalkAndTheDoubleEar
open Catalog

def words : List String := ["מאי", "נושא", "אלומותיו", "א\"ר", "חסדא", "ואמרי", "לה", "במתניתא", "תנא", "קנה", "זרת", "שיבולת", "זרתים"]

abbrev harvest294 (stalk ear : Nat) := stalk = 1 ∧ ear = 2

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 1 = ["חסדא"]) else
  false

theorem textualCase (s e : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 3 = ["מאי", "נושא", "אלומותיו"] ∧
     (words.drop 9).take 4 = ["קנה", "זרת", "שיבולת", "זרתים"]) ∧
    (harvest294 s e → e = 2*s ∧ s+e = 3) := by
  refine ⟨by decide, ?_⟩
  unfold harvest294
  omega

theorem consequence (s e : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 8 = ["ואמרי", "לה", "במתניתא", "תנא", "קנה", "זרת", "שיבולת", "זרתים"]) ∧
    (harvest294 s e → s ≠ 3*e ∧ s ≠ 4*e) := by
  refine ⟨by decide, ?_⟩
  unfold harvest294
  omega

end Talmud.TheStalkAndTheDoubleEar
