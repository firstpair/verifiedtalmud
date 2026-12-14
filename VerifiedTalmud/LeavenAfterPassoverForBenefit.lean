import VerifiedTalmud.Catalog
/-! 29a:1. The flags mark Rabbi Yosei HaGelili’s view and that Passover is still in force. Rabbi Shimon permits benefit after Passover even from a Jew’s leaven. Rabbi Yosei HaGelili permits benefit even during Passover, while on the other view it is forbidden then. -/
namespace Talmud.LeavenAfterPassoverForBenefit
open Catalog

def words : List String := ["דישראל", "נמי", "מישרא", "קא", "שרי", "ואי", "ר'", "יוסי", "הגלילי", "אפי'", "תוך", "זמנו", "נמי", "מישרא", "קא", "שרי", "בהנאה"]

abbrev benefitAllowed (yoseHaGelilisView duringPassover : Bool) : Bool := yoseHaGelilisView || !duringPassover

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 7).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 5 = ["דישראל", "נמי", "מישרא", "קא", "שרי"]) ∧
    (benefitAllowed y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 10).take 7 = ["תוך", "זמנו", "נמי", "מישרא", "קא", "שרי", "בהנאה"]) ∧
    (benefitAllowed true d = true ∧ benefitAllowed false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LeavenAfterPassoverForBenefit
