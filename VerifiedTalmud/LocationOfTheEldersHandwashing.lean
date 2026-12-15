import VerifiedTalmud.Catalog
/-! 46b:8. The subject is specified by proximity and the object follows the washing verb. The final occurrence supplies a location for washing, identified as the site of the rite. -/
namespace Talmud.LocationOfTheEldersHandwashing
open Catalog

def words : List String := ["זקני", "העיר", "רוחצין", "ידיהן", "כו'", "ת\"ר", "(דברים", "כא,", "ו)", "וכל", "זקני", "העיר", "ההיא", "הקרובים", "אל", "החלל", "ירחצו", "את", "ידיהם", "על", "העגלה", "הערופה", "בנחל", "שאין", "ת\"ל", "הערופה", "ומה", "ת\"ל", "הערופה", "על", "מקום", "עריפתה", "של", "עגלה"]

abbrev after66 (w : String) := (words.drop (words.idxOf w + 1)).take 2

theorem textualCase  :
    ((words.drop 9).take 10 = ["וכל", "זקני", "העיר", "ההיא", "הקרובים", "אל", "החלל", "ירחצו", "את", "ידיהם"]) ∧
    (after66 "הקרובים" = ["אל","החלל"] ∧ after66 "ירחצו" = ["את","ידיהם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 2 = ["הערופה", "בנחל"] ∧
     (words.drop 28).take 6 = ["הערופה", "על", "מקום", "עריפתה", "של", "עגלה"]) ∧
    (words.count "הערופה" = 3 ∧ (words.reverse.take 5).reverse = ["על","מקום","עריפתה","של","עגלה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LocationOfTheEldersHandwashing
