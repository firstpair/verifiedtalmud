import VerifiedTalmud.Catalog
/-! 15a:5–7. A true flag marks the one called Aḥer. The model records only the stated exception. The first flag is her initial recognition by name, the second his uprooting a radish on Shabbat before her. Her conclusion is that he is another person. -/
namespace Talmud.AherExcluded
open Catalog

def paragraph5 : List String := ["אחר", "קיצץ", "בנטיעות", "עליו", "הכתוב", "אומר", "(קהלת", "ה,", "ה)", "אל", "תתן", "את", "פיך", "לחטיא", "את", "בשרך", "מאי", "היא", "חזא", "מיטטרון", "דאתיהבא", "ליה", "רשותא", "למיתב", "למיכתב", "זכוותא", "דישראל", "אמר", "גמירא", "דלמעלה", "לא", "הוי", "לא", "ישיבה", "ולא", "תחרות", "ולא", "עורף", "ולא", "עיפוי", "שמא", "חס", "ושלום", "ב'", "רשויות", "הן"]
def paragraph6 : List String := ["אפקוהו", "למיטטרון", "ומחיוהו", "שיתין", "פולסי", "דנורא", "א\"ל", "מ\"ט", "כי", "חזיתיה", "לא", "קמת", "מקמיה", "איתיהיבא", "ליה", "רשותא", "למימחק", "זכוותא", "דאחר", "יצתה", "בת", "קול", "ואמרה", "(ירמיהו", "ג,", "יד)", "שובו", "בנים", "שובבים", "חוץ", "מאחר"]
def paragraph7 : List String := ["אמר", "הואיל", "ואיטריד", "ההוא", "גברא", "מההוא", "עלמא", "ליפוק", "ליתהני", "בהאי", "עלמא", "נפק", "אחר", "לתרבות", "רעה", "נפק", "אשכח", "זונה", "תבעה", "אמרה", "ליה", "ולאו", "אלישע", "בן", "אבויה", "את", "עקר", "פוגלא", "ממישרא", "בשבת", "ויהב", "לה", "אמרה", "אחר", "הוא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev invited (isAher : Bool) := !isAher
abbrev recognized (named violates : Bool) := named && !violates

def inPassage (p : Person) : Bool :=
  if p = «elisha-ben-abuya» then decide ((words.drop 101).take 1 = ["אבויה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «elisha-ben-abuya» = true ∧
     (words.drop 0).take 3 = ["אחר", "קיצץ", "בנטיעות"] ∧
     (words.drop 72).take 5 = ["שובו", "בנים", "שובבים", "חוץ", "מאחר"]) ∧
    (invited a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (v : Bool) :
    (inPassage «elisha-ben-abuya» = true ∧
     (words.drop 98).take 5 = ["ולאו", "אלישע", "בן", "אבויה", "את"] ∧
     (words.drop 103).take 6 = ["עקר", "פוגלא", "ממישרא", "בשבת", "ויהב", "לה"] ∧
     (words.drop 109).take 3 = ["אמרה", "אחר", "הוא"]) ∧
    (recognized true v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AherExcluded
