import VerifiedTalmud.Catalog
/-! 70a:7–8. One blessing on the Torah, three in their fixed forms (service, thanksgiving, pardon), three separate ones (Temple, priests, Israel) and one for the rest of the prayer: with three and three the total is eight. The first flag marks that the High Priest has finished reading, the second that the scroll is brought to display its beauty. With the reading over, each brings his scroll to show it to the public. -/
namespace Talmud.EightBlessingsAfterTheReading
open Catalog

def paragraph7 : List String := ["ומברך", "עליה", "שמונה", "ברכות", "ת\"ר", "על", "התורה", "כדרך", "שמברכים", "בבית", "הכנסת", "על", "העבודה", "ועל", "ההודאה", "ועל", "מחילת", "העון", "כתיקנה", "ועל", "המקדש", "בפני", "עצמו", "ועל", "הכהנים", "בפני", "עצמן", "ועל", "ישראל", "בפני", "עצמן", "ועל", "שאר", "תפלה"]
def paragraph8 : List String := ["ת\"ר", "ושאר", "התפלה", "רנה", "תחינה", "בקשה", "מלפניך", "על", "עמך", "ישראל", "שצריכין", "להושע", "וחותם", "בשומע", "תפלה", "ואח\"כ", "כל", "אחד", "ואחד", "מביא", "ספר", "תורה", "מביתו", "וקורא", "בו", "כדי", "להראות", "חזותו", "לרבים"]

def words : List String := paragraph7 ++ paragraph8
abbrev blessings (fixedForm separate : Nat) : Nat := 1 + fixedForm + separate + 1
abbrev bringsScroll (afterReading forDisplay : Bool) : Bool := afterReading && forDisplay

theorem textualCase (k : Nat) :
    ((words.drop 0).take 4 = ["ומברך", "עליה", "שמונה", "ברכות"]) ∧
    (k = 3 → blessings k k = 8) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (d : Bool) :
    ((words.drop 59).take 4 = ["כדי", "להראות", "חזותו", "לרבים"]) ∧
    (bringsScroll true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EightBlessingsAfterTheReading
