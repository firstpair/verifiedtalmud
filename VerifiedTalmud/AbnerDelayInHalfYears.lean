import VerifiedTalmud.Catalog
/-! 20a:11–12. The explanation offered on the reading that he protested gives two and a half years. Counting in half-years yields a unique whole-year decomposition when the remainder is less than two. Assuming twelve equal accounting months per year, the reported delay adds thirty months to any starting date. This makes no calendrical claim about intercalation. -/
namespace Talmud.AbnerDelayInHalfYears
open Catalog

def paragraph11 : List String := ["מאן", "דאמר", "לא", "מיחה", "הכי", "קאמר", "ידיך", "לא", "אסורות", "ורגליך", "לא", "לנחשתים", "הוגשו", "מאי", "טעמא", "לא", "מחית", "(שמואל", "ב", "ג,", "לד)", "כנפול", "לפני", "בני", "עולה", "נפלת", "ומ\"ד", "מיחה", "ולא", "נענה", "איתמהויי", "מתמה", "הכמות", "נבל", "ימות", "ידיך", "לא", "אסורות", "ורגליך", "לא", "לנחשתים", "מכדי", "מחויי", "מחית", "מ\"ט", "כנפול", "לפני", "בני", "עולה", "נפלת"]
def paragraph12 : List String := ["למאן", "דאמר", "מיחה", "מ\"ט", "איענש", "א\"ר", "נחמן", "(ברבי)", "יצחק", "ששהא", "מלכות", "בית", "דוד", "שתי", "שנים", "ומחצה:"]

def words : List String := paragraph11 ++ paragraph12
def delayed (whole extra : Nat) := 2 * whole + extra

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 56).take 3 = ["נחמן", "(ברבי)", "יצחק"]) else
  if p = «king-david» then decide ((words.drop 62).take 1 = ["דוד"]) else
  false

theorem textualCase (y e : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 50).take 3 = ["למאן", "דאמר", "מיחה"] ∧
     (words.drop 59).take 7 = ["ששהא", "מלכות", "בית", "דוד", "שתי", "שנים", "ומחצה:"]) ∧
    (e < 2 → (delayed y e = 5 ↔ y = 2 ∧ e = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold delayed
  omega

theorem consequence (start : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 60).take 6 = ["מלכות", "בית", "דוד", "שתי", "שנים", "ומחצה:"]) ∧
    (start + 6 * delayed 2 1 = start + 30 ∧ start + 24 < start + 6 * delayed 2 1 ∧ start + 6 * delayed 2 1 < start + 36) := by
  refine ⟨by decide, ?_⟩
  unfold delayed
  omega

end Talmud.AbnerDelayInHalfYears
