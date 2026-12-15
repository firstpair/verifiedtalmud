import VerifiedTalmud.Catalog
/-! 13a:10–12. The first flag marks ink with iron sulfate, the second writing that can be erased. The Torah requires writing that can be blotted out for the sota, and sulfate ink cannot be. The first flag marks sulfate, the second a fly landing on a letter. The scribe, expert in spelling, guarded even against a fly erasing the crown of a dalet and making it a resh; without sulfate a fly could do so. -/
namespace Talmud.IronSulfateAndTheFly
open Catalog

def paragraph10 : List String := ["אמרתי", "לו", "דבר", "אחד", "יש", "לי", "וקנקנתום", "שמו", "שאני", "מטיל", "לתוך", "הדיו", "אמר", "לי", "וכי", "מטילין", "קנקנתום", "לתוך", "הדיו", "והלא", "אמרה", "תורה", "(במדבר", "ה,", "כג)", "וכתב", "(במדבר", "ה,", "כג)", "ומחה", "כתב", "שיכול", "למחות"]
def paragraph11 : List String := ["מאי", "קא\"ל", "ומאי", "קא", "מהדר", "ליה"]
def paragraph12 : List String := ["הכי", "קא\"ל", "לא", "מיבעיא", "בחסירות", "וביתירות", "[דלא", "טעינא]", "דבקי", "אנא", "אלא", "אפילו", "מיחש", "לזבוב", "נמי", "דילמא", "אתי", "ויתיב", "אתגיה", "דדל\"ת", "ומחיק", "ליה", "ומשוי", "ליה", "רי\"ש", "דבר", "אחד", "יש", "לי", "וקנקנתום", "שמו", "שאני", "מטיל", "לתוך", "הדיו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev fitForSota (sulfate erasable : Bool) : Bool := erasable && !sulfate
abbrev letterSafe (sulfate flyLands : Bool) : Bool := sulfate || !flyLands

theorem textualCase (e : Bool) :
    ((words.drop 30).take 3 = ["כתב", "שיכול", "למחות"]) ∧
    (fitForSota true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 49).take 5 = ["אלא", "אפילו", "מיחש", "לזבוב", "נמי"]) ∧
    (letterSafe true true = true ∧ letterSafe false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IronSulfateAndTheFly
