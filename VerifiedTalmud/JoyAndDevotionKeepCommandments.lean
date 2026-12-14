import VerifiedTalmud.Catalog
/-! 130a:13–14. A true flag marks a commandment accepted in joy, such as circumcision; the false case is one accepted in strife. A true flag marks a commandment for which Israel gave their lives under persecution; tefillin is the example of the false case. -/
namespace Talmud.JoyAndDevotionKeepCommandments
open Catalog

def paragraph13 : List String := ["תניא", "רשב\"ג", "אומר", "כל", "מצוה", "שקיבלו", "עליהם", "בשמחה", "כגון", "מילה", "דכתיב", "(תהלים", "קיט,", "קסב)", "שש", "אנכי", "על", "אמרתך", "כמוצא", "שלל", "רב", "עדיין", "עושין", "אותה", "בשמחה", "וכל", "מצוה", "שקבלו", "עליהם", "בקטטה", "כגון", "עריות", "דכתיב", "(במדבר", "יא,", "י)", "וישמע", "משה", "את", "העם", "בוכה", "למשפחותיו", "על", "עסקי", "משפחותיו", "עדיין", "עושין", "אותה", "בקטטה", "דליכא", "כתובה", "דלא", "רמו", "בה", "תיגרא"]
def paragraph14 : List String := ["תניא", "ר\"ש", "בן", "אלעזר", "אומר", "כל", "מצוה", "שמסרו", "ישראל", "עצמן", "עליהם", "למיתה", "בשעת", "גזרת", "המלכות", "כגון", "עבודת", "כוכבים", "ומילה", "עדיין", "היא", "מוחזקת", "בידם", "וכל", "מצוה", "שלא", "מסרו", "ישראל", "עצמן", "עליה", "למיתה", "בשעת", "גזרת", "המלכות", "כגון", "תפילין", "עדיין", "היא", "מרופה", "בידם"]

def words : List String := paragraph13 ++ paragraph14
abbrev stillJoyful (acceptedInJoy : Bool) := acceptedInJoy
abbrev heldFirmly (livesGiven : Bool) := livesGiven

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 36).take 2 = ["וישמע", "משה"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 21).take 4 = ["עדיין", "עושין", "אותה", "בשמחה"]) ∧
    (stillJoyful j = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (g : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 74).take 4 = ["עדיין", "היא", "מוחזקת", "בידם"]) ∧
    (heldFirmly g = false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.JoyAndDevotionKeepCommandments
