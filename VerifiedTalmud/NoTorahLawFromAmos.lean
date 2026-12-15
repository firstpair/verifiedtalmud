import VerifiedTalmud.Catalog
/-! 23a:8–9. The first flag marks that creation is said of the thing, the second that the verse may serve as a source. Wind is “created” in Amos, so if Amos could be used, a woman who discharges an amorphous form would be impure as after childbirth. The first flag marks a source in the Torah, the second a matter of Torah law. Torah law is derived only from the Torah, not from the Prophets, so the verse in Amos is not used. -/
namespace Talmud.NoTorahLawFromAmos
open Catalog

def paragraph8 : List String := ["אלא", "מעתה", "המפלת", "רוח", "תהא", "אמו", "טמאה", "לידה", "הואיל", "ונאמרה", "בו", "בריאה", "כאדם", "דכתיב", "(עמוס", "ד", ")", "ובורא", "רוח", "וכי", "תימא", "לא", "מופנה", "מדהוה", "ליה", "למכתב", "יוצר", "הרים", "ורוח", "וכתיב", "ובורא", "רוח", "ש\"מ", "לאפנויי"]
def paragraph9 : List String := ["א\"ל", "דנין", "דברי", "תורה", "מדברי", "תורה", "ואין", "דנין", "דברי", "תורה", "מדברי", "קבלה"]

def words : List String := paragraph8 ++ paragraph9
abbrev impureByCreation (creationStated sourceUsable : Bool) : Bool := creationStated && sourceUsable
abbrev canDerive (fromTorah aboutTorahLaw : Bool) : Bool := fromTorah || !aboutTorahLaw

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["אלא", "מעתה", "המפלת", "רוח", "תהא", "אמו", "טמאה", "לידה"]) ∧
    (impureByCreation true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 40).take 6 = ["ואין", "דנין", "דברי", "תורה", "מדברי", "קבלה"]) ∧
    (canDerive false true = false ∧ canDerive true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoTorahLawFromAmos
