import VerifiedTalmud.Catalog
/-! 72b:13–19. The flag marks a pursuer. Rav Huna draws no distinction between an adult and a minor and relies on the tanna of the burglar. The flag marks a scholar. The Gemara uses this view to deflect a proof for Rav Huna. -/
namespace Talmud.PursuerWithoutWarning
open Catalog

def paragraph13 : List String := ["אמר", "רב", "הונא", "קטן", "הרודף", "ניתן", "להצילו", "בנפשו", "קסבר", "רודף", "אינו", "צריך", "התראה", "לא", "שנא", "גדול", "ולא", "שנא", "קטן"]
def paragraph14 : List String := ["איתיביה", "רב", "חסדא", "לרב", "הונא", "יצא", "ראשו", "אין", "נוגעין", "בו", "לפי", "שאין", "דוחין", "נפש", "מפני", "נפש", "ואמאי", "רודף", "הוא", "שאני", "התם", "דמשמיא", "קא", "רדפי", "לה"]
def paragraph15 : List String := ["נימא", "מסייעא", "ליה", "רודף", "שהיה", "רודף", "אחר", "חבירו", "להורגו", "אומר", "לו", "ראה", "שישראל", "הוא", "ובן", "ברית", "הוא", "והתורה", "אמרה", "(בראשית", "ט,", "ו)", "שופך", "דם", "האדם", "באדם", "דמו", "ישפך", "אמרה", "תורה", "הצל", "דמו", "של", "זה", "בדמו", "של", "זה"]
def paragraph16 : List String := ["ההיא", "רבי", "יוסי", "ברבי", "יהודה", "היא", "דתניא", "רבי", "יוסי", "בר'", "יהודה", "אומר", "חבר", "אין", "צריך", "התראה", "לפי", "שלא", "ניתנה", "התראה", "אלא", "להבחין", "בין", "שוגג", "למזיד"]
def paragraph17 : List String := ["ת\"ש", "רודף", "שהיה", "רודף", "אחר", "חבירו", "להורגו", "אמר", "לו", "ראה", "שישראל", "הוא", "ובן", "ברית", "הוא", "והתורה", "אמרה", "שופך", "דם", "האדם", "באדם", "דמו", "ישפך", "אם", "אמר", "יודע", "אני", "שהוא", "כן", "פטור", "ע\"מ", "כן", "אני", "עושה", "חייב"]
def paragraph18 : List String := ["לא", "צריכא", "דקאי", "בתרי", "עיברי", "דנהרא", "דלא", "מצי", "אצוליה", "מאי", "איכא", "דבעי", "איתויי", "לבי", "דינא", "בי", "דינא", "בעי", "התראה"]
def paragraph19 : List String := ["איבעית", "אימא", "אמר", "לך", "רב", "הונא", "אנא", "דאמרי", "כתנא", "דמחתרת", "דאמר", "מחתרתו", "זו", "היא", "התראתו:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev needsWarning (pursuer : Bool) := !pursuer
abbrev scholarNeedsWarning (scholar : Bool) := !scholar

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 1 = ["חסדא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 83).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 3).take 5 = ["קטן", "הרודף", "ניתן", "להצילו", "בנפשו"] ∧
     (words.drop 171).take 4 = ["מחתרתו", "זו", "היא", "התראתו:"]) ∧
    (needsWarning p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 93).take 4 = ["חבר", "אין", "צריך", "התראה"]) ∧
    (scholarNeedsWarning s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PursuerWithoutWarning
