import VerifiedTalmud.Catalog
/-! 19a:25–26. The first flag marks phylacteries of the arm, the second a gap on the head where the head phylacteries rest. “He shall put on upon his flesh” means nothing may come between the vestment and his flesh, so phylacteries on the arm interpose. The flags are as before. The priest’s hair was visible between the frontplate and the mitre, and there he placed his head phylacteries, so they are not between a vestment and his flesh. -/
namespace Talmud.HeadPhylacteriesBetweenFrontplateAndMitre
open Catalog

def paragraph25 : List String := ["מאי", "שנא", "דיד", "דכתיב", "(ויקרא", "ו,", "ג)", "ילבש", "על", "בשרו", "שלא", "יהא", "דבר", "חוצץ", "בינו", "לבשרו", "דראש", "נמי", "כתיב", "(שמות", "כט,", "ו)", "ושמת", "המצנפת", "על", "ראשו"]
def paragraph26 : List String := ["תנא", "שערו", "היה", "נראה", "בין", "ציץ", "למצנפת"]

def words : List String := paragraph25 ++ paragraph26
abbrev interposes (onArm gapOnHead : Bool) : Bool := onArm || !gapOnHead

theorem textualCase (g : Bool) :
    ((words.drop 7).take 9 = ["ילבש", "על", "בשרו", "שלא", "יהא", "דבר", "חוצץ", "בינו", "לבשרו"]) ∧
    (interposes true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 27).take 6 = ["שערו", "היה", "נראה", "בין", "ציץ", "למצנפת"]) ∧
    (interposes false true = false ∧ interposes false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadPhylacteriesBetweenFrontplateAndMitre
