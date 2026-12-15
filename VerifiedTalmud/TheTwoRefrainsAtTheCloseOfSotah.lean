import VerifiedTalmud.Catalog
/-! 49b:1–3. Compare the last three words after the two differently phrased questions about reliance. Use expensive and cheap as complementary alternatives in this literary contrast. -/
namespace Talmud.TheTwoRefrainsAtTheCloseOfSotah
open Catalog

def paragraph1 : List String := ["אזלא", "ודלדלה", "ואין", "שואל", "ואין", "מבקש", "על", "מי", "יש", "להשען", "על", "אבינו", "שבשמים"]
def paragraph2 : List String := ["בעקבות", "משיחא", "חוצפא", "יסגא", "ויוקר", "יאמיר", "הגפן", "תתן", "פריה", "והיין", "ביוקר", "ומלכות", "תהפך", "למינות", "ואין", "תוכחת", "בית", "וועד", "יהיה", "לזנות", "והגליל", "יחרב", "והגבלן", "ישום", "ואנשי", "הגבול", "יסובבו", "מעיר", "לעיר", "ולא", "יחוננו"]
def paragraph3 : List String := ["וחכמות", "סופרים", "תסרח", "ויראי", "חטא", "ימאסו", "והאמת", "תהא", "נעדרת", "נערים", "פני", "זקנים", "ילבינו", "זקנים", "יעמדו", "מפני", "קטנים", "בן", "מנוול", "אב", "בת", "קמה", "באמה", "כלה", "בחמותה", "אויבי", "איש", "אנשי", "ביתו", "פני", "הדור", "כפני", "הכלב", "הבן", "אינו", "מתבייש", "מאביו", "ועל", "מה", "יש", "לנו", "להשען", "על", "אבינו", "שבשמים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev firstEnding := paragraph1.reverse.take 3
abbrev lastEnding := paragraph3.reverse.take 3
abbrev paradox (fruit costly : Bool) := fruit && costly

theorem textualCase  :
    ((words.drop 6).take 7 = ["על", "מי", "יש", "להשען", "על", "אבינו", "שבשמים"] ∧
     (words.drop 81).take 8 = ["ועל", "מה", "יש", "לנו", "להשען", "על", "אבינו", "שבשמים"]) ∧
    (firstEnding = lastEnding ∧ lastEnding.reverse = ["על","אבינו","שבשמים"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f c : Bool) :
    ((words.drop 19).take 5 = ["הגפן", "תתן", "פריה", "והיין", "ביוקר"]) ∧
    (paradox f c = true ↔ ¬ (f = true → c = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.TheTwoRefrainsAtTheCloseOfSotah
