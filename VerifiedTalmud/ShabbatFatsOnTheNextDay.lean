import VerifiedTalmud.Catalog
/-! 114a:10–12. The first flag selects Rabbi Yishmael’s view, the second that the next day is Yom Kippur rather than a Festival. Rabbi Yishmael permits them even on Yom Kippur; on a Festival vows are offered anyway. On his view the fats are burned on a following Festival but not on Yom Kippur, so the two views differ only when Yom Kippur follows Shabbat. -/
namespace Talmud.ShabbatFatsOnTheNextDay
open Catalog

def paragraph10 : List String := ["ר'", "ישמעאל", "אומר", "מקפלין", "כו':", "ת\"ר", "(במדבר", "כח,", "י)", "עולת", "שבת", "בשבתו", "לימד", "על", "חלבי", "שבת", "שקריבין", "ביום", "הכיפורים", "יכול", "אף", "של", "יוה\"כ", "בשבת", "ת\"ל", "בשבתו", "דברי", "רבי", "ישמעאל"]
def paragraph11 : List String := ["ר'", "עקיבא", "אומר", "עולת", "שבת", "בשבתו", "לימד", "על", "חלבי", "שבת", "שקרבים", "ביו\"ט", "יכול", "אף", "ביוה\"כ", "ת\"ל", "בשבתו"]
def paragraph12 : List String := ["כשתמצא", "לומר", "לדברי", "רבי", "ישמעאל", "נדרים", "ונדבות", "קריבין", "ביו\"ט", "וכי", "איצטריך", "קרא", "ליוה\"כ", "לדברי", "ר\"ע", "נדרים", "ונדבות", "אין", "קרבין", "ביו\"ט", "וכי", "איצטריך", "קרא", "למישרא", "בי\"ט", "אמר", "ר'", "זירא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev shabbatFatsOn (yishmaelView nextIsYomKippur : Bool) : Bool := yishmaelView || !nextIsYomKippur

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 26).take 3 = ["דברי", "רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 30).take 3 = ["עקיבא", "אומר", "עולת"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 7 = ["לימד", "על", "חלבי", "שבת", "שקריבין", "ביום", "הכיפורים"]) ∧
    (shabbatFatsOn true y = true ∧ shabbatFatsOn false true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 8 = ["עולת", "שבת", "בשבתו", "לימד", "על", "חלבי", "שבת", "שקרבים"]) ∧
    (shabbatFatsOn false y = !y ∧ (shabbatFatsOn true y = shabbatFatsOn false y ↔ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ShabbatFatsOnTheNextDay
