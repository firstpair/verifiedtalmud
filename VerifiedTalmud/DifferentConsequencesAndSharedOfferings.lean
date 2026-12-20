import VerifiedTalmud.Catalog
/-! 9a:13, 9a:18, 9a:24–25. In the baraita used for Rabbi Yehuda HaNasi’s reading, record stoning and destruction of property as two indicators in the individual and city cases. Their opposite values leave room to ask separately about inadvertent conduct. Following Rav Ḥilkiya’s objection, compare a different prescribed remedy with the possibility that none is supplied. Given an obligation, the shared rule matters even when the alternative is unavailable. Use the proposed chapter restriction. Set aside Beit Shammai against Beit Hillel, then test the separate challenge from Rabbi Shimon’s dispute. This describes the objection before its resolution. -/
namespace Talmud.DifferentConsequencesAndSharedOfferings
open Catalog

def paragraph13 : List String := ["יחידים", "בסקילה", "לפיכך", "ממונן", "פלט", "מרובין", "בסייף", "לפיכך", "ממונן", "אבד"]
def paragraph18 : List String := ["א\"נ", "צריך", "ואין", "לו", "תקנה", "קמ\"ל"]
def paragraph24 : List String := ["בפרקין", "קא", "אמרינן", "והא", "בית", "שמאי", "מתירין", "את", "הצרות", "לאחין", "ובית", "הלל", "אוסרין"]
def paragraph25 : List String := ["בית", "שמאי", "במקום", "בית", "הלל", "אינה", "משנה", "והרי", "אשת", "אחיו", "שלא", "היה", "בעולמו"]
def context9ap12 : List String := ["אלא", "צבור", "בשאר", "מצות", "מנלן", "יליף", "מעיני", "מעיני", "ורבי", "האי", "תורה", "אחת", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "לפי", "שמצינו", "שחלק", "הכתוב", "בין", "יחידים", "למרובים"]
def context9ap15 : List String := ["מתקיף", "לה", "רב", "חלקיה", "מהגרוניא", "טעמא", "דכתב", "רחמנא", "תורה", "אחת", "יהיה", "לכם", "הא", "לאו", "הכי", "ה\"א", "נחלק", "מאי", "לייתו", "לייתו", "פר", "צבור", "בשאר", "מצות", "הוא", "דמייתו"]
def context9ap14 : List String := ["יכול", "נחלוק", "בקרבנותיהן", "תלמוד", "לומר", "תורה", "אחת", "יהיה", "לכם"]
def context9ap17 : List String := ["איצטריך", "ס\"ד", "אמינא", "הואיל", "וצבור", "בהוראה", "מייתו", "פר", "לעולה", "ושעיר", "לחטאת", "אינהו", "נמי", "ניתו", "איפכא"]
def context9bp1 : List String := ["דפליגי", "ר\"ש", "ורבנן", "וקתני", "בנולד"]
def context9ap21 : List String := ["אמו", "אנוסת", "אביו", "פלוגתא", "דרבי", "יהודה", "ורבנן", "היא", "ובפלוגתא", "לא", "קא", "מיירי"]
def words : List String := paragraph13 ++ paragraph18 ++ paragraph24 ++ paragraph25

def outcome (city : Bool) := (!city, city)
def counted (inChapter disputed setAside : Bool) :=
  inChapter && disputed && !setAside

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context9ap12.drop 8).take 4 = ["ורבי", "האי", "תורה", "אחת"]) else
  if p = «rav-hilkiya-from-hagronya» then decide ((context9ap15.drop 2).take 3 = ["רב", "חלקיה", "מהגרוניא"]) else
  if p = «shimon-bar-yochai» then decide ((context9bp1.drop 0).take 4 = ["דפליגי", "ר\"ש", "ורבנן", "וקתני"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context9ap21.drop 4).take 4 = ["דרבי", "יהודה", "ורבנן", "היא"]) else
  false

theorem twoConsequences (c : Bool) :
    (inPassage «rabi» = true ∧
     (context9ap14.drop 5).take 4 = ["תורה", "אחת", "יהיה", "לכם"] ∧
     (words.drop 0).take 10 = ["יחידים", "בסקילה", "לפיכך", "ממונן", "פלט", "מרובין", "בסייף", "לפיכך", "ממונן", "אבד"]) ∧
    ((outcome c).1 = !(outcome c).2 ∧ (outcome c).2 = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem noSpecifiedAlternative (obliged alternative : Bool) :
    (inPassage «rav-hilkiya-from-hagronya» = true ∧
     (context9ap14.drop 5).take 4 = ["תורה", "אחת", "יהיה", "לכם"] ∧
     (context9ap17.drop 11).take 4 = ["אינהו", "נמי", "ניתו", "איפכא"] ∧
     (words.drop 11).take 4 = ["צריך", "ואין", "לו", "תקנה"]) ∧
    ((obliged && (alternative || true)) ≠ (obliged && alternative) ↔ obliged = true ∧ alternative = false) := by
  refine ⟨by decide, ?_⟩
  cases obliged <;> cases alternative <;> decide

theorem withinTheChapter (discount : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 7 = ["והא", "בית", "שמאי", "מתירין", "את", "הצרות", "לאחין"] ∧
     (words.drop 36).take 6 = ["והרי", "אשת", "אחיו", "שלא", "היה", "בעולמו"]) ∧
    (counted true true true = false ∧ (counted true true discount = true ↔ discount = false)) := by
  refine ⟨by decide, ?_⟩
  cases discount <;> decide

end Talmud.DifferentConsequencesAndSharedOfferings
