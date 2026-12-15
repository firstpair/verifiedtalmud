import VerifiedTalmud.Catalog
/-! 70a:13–15. A knife found on the fourteenth may be used at once, being presumed immersed for the Paschal lamb; on the thirteenth it is immersed again, and a cleaver is immersed again either way. The first flag marks a cleaver; the second that it was found on the fourteenth. If the mishna is ben Teima’s, the Festival peace-offering also may not have its bones broken, so a cleaver has no use on the fourteenth and is not presumed immersed. The first flag marks the Paschal lamb; the second that the Festival offering’s bones may not be broken. Ben Teima is left unnamed: the catalog’s Yehuda ben Tema is not certainly the same Tanna. -/
namespace Talmud.KnifeAndCleaverFoundOnTheFourteenth
open Catalog

def paragraph13 : List String := ["ת\"ש", "סכין", "שנמצאת", "בארבעה", "עשר", "שוחט", "בה", "מיד", "בשלשה", "עשר", "שונה", "ומטביל", "קופיץ", "בין", "בזה", "ובין", "בזה", "שונה", "ומטביל"]
def paragraph14 : List String := ["מני", "אילימא", "רבנן", "מאי", "שנא", "סכין", "דמטביל", "דחזיא", "לפסח", "קופיץ", "נמי", "הא", "חזי", "לחגיגה"]
def paragraph15 : List String := ["אלא", "לאו", "דבן", "תימא", "היא", "ושמע", "מינה", "יש", "בה", "משום", "שבירת", "העצם"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev reImmerse (isCleaver foundOnFourteenth : Bool) := isCleaver || !foundOnFourteenth
abbrev cleaverUsedOnFourteenth (isPaschal festivalBonesBanned : Bool) := !isPaschal && !festivalBonesBanned

theorem textualCase (f : Bool) :
    ((words.drop 1).take 7 = ["סכין", "שנמצאת", "בארבעה", "עשר", "שוחט", "בה", "מיד"]) ∧
    (reImmerse false true = false ∧ reImmerse true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    ((words.drop 38).take 7 = ["ושמע", "מינה", "יש", "בה", "משום", "שבירת", "העצם"]) ∧
    (cleaverUsedOnFourteenth p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.KnifeAndCleaverFoundOnTheFourteenth
