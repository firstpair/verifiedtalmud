import VerifiedTalmud.Catalog
/-! 46b:18–19. Test the proposed atonement explanation alone. Both need atonement. The reply allows it for the righteous son and withholds it from the others. Under the proposed reading a curse can withhold atonement even when needed. The broader inquiry remains open. -/
namespace Talmud.BurialAndWithheldAtonement
open Catalog

def paragraph18 : List String := ["ת\"ש", "וספדו", "לו", "כל", "ישראל", "וקברו", "אותו", "ואי", "אמרת", "כי", "היכי", "דתיהוי", "ליה", "כפרה", "הנך", "נמי", "ליקברו", "כי", "היכי", "דתיהוי", "להו", "כפרה", "האי", "דצדיק", "הוא", "תיהוי", "ליה", "כפרה", "הנך", "לא", "ליהוי", "להו", "כפרה"]
def paragraph19 : List String := ["ת\"ש", "לא", "יספדו", "ולא", "יקברו", "דלא", "תיהוי", "להו", "כפרה"]

def words : List String := paragraph18 ++ paragraph19
abbrev burial1920 (needed withheld : Bool) := needed && !withheld

theorem textualCase (a b : Bool) :
    ((words.drop 22).take 6 = ["האי", "דצדיק", "הוא", "תיהוי", "ליה", "כפרה"] ∧
     (words.drop 28).take 5 = ["הנך", "לא", "ליהוי", "להו", "כפרה"]) ∧
    (burial1920 true a ≠ burial1920 true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (n w : Bool) :
    ((words.drop 34).take 8 = ["לא", "יספדו", "ולא", "יקברו", "דלא", "תיהוי", "להו", "כפרה"]) ∧
    (burial1920 n w = false ↔ n = false ∨ w = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.BurialAndWithheldAtonement
