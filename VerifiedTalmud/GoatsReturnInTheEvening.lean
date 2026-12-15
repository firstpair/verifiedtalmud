import VerifiedTalmud.Catalog
/-! 25a:6. One bear per goat. The model counts bears brought back, assigning zero to the alternative in which the goats are eaten. Every goat returned with a bear. For a nonempty herd this count differs from the prediction under the accusation. -/
namespace Talmud.GoatsReturnInTheEvening
open Catalog

def words : List String := ["ר'", "חנינא", "בן", "דוסא", "הוו", "ליה", "הנך", "עיזי", "אמרו", "ליה", "קא", "מפסדן", "אמר", "אי", "קא", "מפסדן", "ניכלינהו", "דובי", "ואי", "לא", "כל", "חדא", "וחדא", "תיתי", "לאורתא", "דובא", "בקרנייהו", "לאורתא", "אייתי", "כל", "חדא", "וחדא", "דובא", "בקרנייהו"]

abbrev expectedBears (damage : Bool) (goats : Nat) := if damage then 0 else goats

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-dosa» then decide ((words.drop 1).take 3 = ["חנינא", "בן", "דוסא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 18).take 9 = ["ואי", "לא", "כל", "חדא", "וחדא", "תיתי", "לאורתא", "דובא", "בקרנייהו"]) ∧
    (expectedBears false n = n ∧ expectedBears true n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [expectedBears]

theorem consequence (n : Nat) :
    (inPassage «rabbi-chanina-b-dosa» = true ∧
     (words.drop 27).take 7 = ["לאורתא", "אייתי", "כל", "חדא", "וחדא", "דובא", "בקרנייהו"]) ∧
    (0 < n → expectedBears false n ≠ expectedBears true n) := by
  refine ⟨by decide, ?_⟩
  simp [expectedBears]; omega

end Talmud.GoatsReturnInTheEvening
