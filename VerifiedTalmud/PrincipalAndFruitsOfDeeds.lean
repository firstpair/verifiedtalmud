import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40a:10–12. The flags say the act is a merit and that it produces further deeds. A merit has principal and fruits; a sin has only its principal unless it bears fruit, such as causing others to sin. The flags say one thought to do a mitzva, did it, and was prevented by circumstances. God joins the good thought to the deed, so it counts as if done. -/
namespace Talmud.PrincipalAndFruitsOfDeeds
open Catalog

def paragraph10 : List String := ["הזכות", "יש", "לה", "קרן", "ויש", "לה", "פירות", "שנאמר", "אמרו", "צדיק", "כי", "טוב", "וגו'", "עבירה", "יש", "לה", "קרן", "ואין", "לה", "פירות", "שנאמר", "אוי", "לרשע", "רע", "וגו'"]
def paragraph11 : List String := ["ואלא", "מה", "אני", "מקיים", "(משלי", "א,", "לא)", "ויאכלו", "מפרי", "דרכם", "וממועצותיהם", "ישבעו", "עבירה", "שעושה", "פירות", "יש", "לה", "פירות", "ושאין", "עושה", "פירות", "אין", "לה", "פירות"]
def paragraph12 : List String := ["מחשבה", "טובה", "מצרפה", "למעשה", "שנאמר", "(מלאכי", "ג,", "טז)", "אז", "נדברו", "יראי", "ה'", "איש", "אל", "רעהו", "ויקשב", "ה'", "וישמע", "ויכתב", "ספר", "זכרון", "לפניו", "ליראי", "ה'", "ולחושבי", "שמו", "מאי", "ולחושבי", "שמו", "אמר", "רב", "אסי", "אפילו", "חשב", "אדם", "לעשות", "מצוה", "ונאנס", "ולא", "עשאה", "מעלה", "עליו", "הכתוב", "כאילו", "עשאה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev reward (merit producesFruit : Bool) : Nat := if merit || producesFruit then 2 else 1
abbrev credited (goodThought acted prevented : Bool) : Bool := acted || (goodThought && prevented)


def participant (p : Person) : Bool :=
  if p = «malachi» then decide ((paragraph12.drop 5).take 1 = ["(מלאכי"]) else
  if p = «rav-asi-kiddushin-40a» then decide ((paragraph12.drop 30).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (f : Bool) :
    (participant «malachi» = true ∧
     participant «rav-asi-kiddushin-40a» = true) ∧
    (((words.drop 37).take 6 = ["עבירה", "שעושה", "פירות", "יש", "לה", "פירות"]) ∧
    (reward true f = 2 ∧ reward false false = 1 ∧ reward false true = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (participant «malachi» = true ∧
     participant «rav-asi-kiddushin-40a» = true) ∧
    (((words.drop 49).take 4 = ["מחשבה", "טובה", "מצרפה", "למעשה"]) ∧
    (credited true false true = true ∧ credited false false true = false ∧ credited true false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrincipalAndFruitsOfDeeds
