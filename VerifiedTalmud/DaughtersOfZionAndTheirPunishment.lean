import VerifiedTalmud.CatalogAdditions
/-! 62b:19–20. They walked with erect stature; the first flag marks the haughtiness, the second the erect walk that expresses it. The place where they perfumed themselves became rotted; the flags mark the perfumed place and its rot. -/
namespace Talmud.DaughtersOfZionAndTheirPunishment
open Catalog

def paragraph19 : List String := ["דרש", "רבא", "בריה", "דרב", "עילאי", "מאי", "דכתיב", "(ישעיהו", "ג,", "טז)", "ויאמר", "ה'", "יען", "כי", "גבהו", "בנות", "ציון", "שהיו", "מהלכות", "בקומה", "זקופה", "ותלכנה", "נטויות", "גרון", "שהיו", "מהלכות", "עקב", "בצד", "גודל", "ומשקרות", "עינים", "דהוה", "מלאן", "כוחלא", "לעינייהו", "ומרמזן", "הלוך", "וטפוף", "שהיו", "מהלכות", "ארוכה", "בצד", "קצרה", "(ישעיהו", "ג,", "טז)", "וברגליהן", "תעכסנה", "אמר", "רב", "יצחק", "דבי", "ר'", "אמי", "מלמד", "שמטילות", "מור", "ואפרסמון", "במנעליהן", "ומהלכות", "בשוקי", "ירושלים", "וכיון", "שמגיעות", "אצל", "בחורי", "ישראל", "בועטות", "בקרקע", "ומתיזות", "עליהם", "ומכניסות", "בהן", "יצר", "הרע", "כארס", "בכעוס"]
def paragraph20 : List String := ["מאי", "פורענותיהם", "כדדריש", "רבה", "בר", "עולא", "(ישעיהו", "ג,", "כד)", "והיה", "תחת", "בושם", "מק", "יהיה", "מקום", "שהיו", "מתבשמות", "בו", "נעשה", "נמקים", "נמקים", "(ישעיהו", "ג,", "כד)", "ותחת", "חגורה", "נקפה", "מקום", "שהיו", "חגורות", "בצלצול", "נעשה", "נקפים", "נקפים", "(ישעיהו", "ג,", "כד)", "ותחת", "מעשה", "מקשה", "קרחה", "מקום", "שהיו", "מתקשטות", "בו", "נעשה", "קרחים", "קרחים", "(ישעיהו", "ג,", "כד)", "ותחת", "פתיגיל", "מחגורת", "שק", "פתחים", "המביאין", "לידי", "גילה", "יהיו", "למחגורת", "שק", "(ישעיהו", "ג,", "כד)", "כי", "תחת", "יופי", "אמר", "רבא", "היינו", "דאמרי", "אינשי", "חלופי", "שופרא", "כיבא"]

def words : List String := paragraph19 ++ paragraph20
abbrev punished (haughty walkedErect : Bool) := haughty && walkedErect
abbrev samePlace (perfumedThere rottedThere : Bool) := perfumedThere && rottedThere

def inPassage (p : Person) : Bool :=
  if p = «rava-son-of-rav-ilai» then decide ((words.drop 1).take 4 = ["רבא", "בריה", "דרב", "עילאי"]) else
  if p = «rabbah-bar-ulla» then decide ((words.drop 80).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava-son-of-rav-ilai» = true ∧
     (words.drop 17).take 4 = ["שהיו", "מהלכות", "בקומה", "זקופה"]) ∧
    (punished true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 91).take 7 = ["מקום", "שהיו", "מתבשמות", "בו", "נעשה", "נמקים", "נמקים"]) ∧
    (samePlace true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DaughtersOfZionAndTheirPunishment
