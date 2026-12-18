import VerifiedTalmud.Catalog
/-! 40b:4–6. The flags say whether the term is superfluous in each verse. The term is superfluous there as well, so it is free on both sides. -/
namespace Talmud.FreeOnBothSides
open Catalog

def paragraph4 : List String := ["בהיטב", "היטב", "ילפינן", "מהדדי", "וגזירה", "שוה", "מופנה", "דאי", "לא", "מופנה", "איכא", "למיפרך", "לאיי", "אפנויי", "מופני", "מדהוה", "ליה", "למיכתב", "ודרשו", "וחקרו", "ושני", "קרא", "בדיבוריה", "בהיטב", "שמע", "מינה", "לאפנויי"]
def paragraph5 : List String := ["ואכתי", "מופנה", "מצד", "אחד", "הוא", "בשלמא", "הנך", "תרתי", "מופנה", "הוא", "משום", "דהוה", "ליה", "למכתב", "אלא", "עיר", "הנדחת", "מאי", "הוה", "ליה", "למכתב", "הא", "כתיבא", "כולהו"]
def paragraph6 : List String := ["התם", "נמי", "אפנויי", "מופנה", "מדהוה", "ליה", "למכתב", "דרוש", "תדרוש", "או", "חקור", "תחקור", "ושני", "קרא", "בדיבוריה", "בהיטב", "שמע", "מינה", "לאפנויי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev usable2232 (freeA freeB : Bool) := freeA && freeB

theorem textualCase (a b : Bool) :
    ((words.drop 4).take 8 = ["וגזירה", "שוה", "מופנה", "דאי", "לא", "מופנה", "איכא", "למיפרך"]) ∧
    (usable2232 a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 51).take 4 = ["התם", "נמי", "אפנויי", "מופנה"]) ∧
    (usable2232 true true = true ∧ usable2232 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FreeOnBothSides
