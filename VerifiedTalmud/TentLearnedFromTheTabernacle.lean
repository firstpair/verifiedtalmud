import VerifiedTalmud.Catalog
/-! 28a:1–2. The first flag marks linen, learned from the Tabernacle; the second marks materials added by the repeated word tent. The first flag marks the curtains, the second the beams. Only the curtains are called the Tabernacle. -/
namespace Talmud.TentLearnedFromTheTabernacle
open Catalog

def paragraph1 : List String := ["ממשכן", "כתיב", "הכא", "(במדבר", "יט,", "יד)", "זאת", "התורה", "אדם", "כי", "ימות", "באהל", "וכתיב", "התם", "(שמות", "מ,", "יט)", "ויפרוש", "את", "האהל", "על", "המשכן", "מה", "להלן", "של", "פשתן", "קרוי", "אהל", "אף", "כאן", "של", "פשתן", "קרוי", "אהל", "אי", "מה", "להלן", "שזורין", "וחוטן", "כפול", "ו'", "אף", "כאן", "שזורין", "וחוטן", "כפול", "ו'", "ת\"ל", "אהל", "אהל", "ריבה", "אי", "אהל", "אהל", "ריבה", "אפילו", "כל", "מילי", "נמי", "אם", "כן", "גזירה", "שוה", "מאי", "אהני", "ליה"]
def paragraph2 : List String := ["ואימא", "מה", "להלן", "קרשים", "אף", "כאן", "קרשים", "אמר", "קרא", "(שמות", "כו,", "ד)", "ועשית", "קרשים", "למשכן", "משכן", "קרוי", "משכן", "ואין", "קרשים", "קרויין", "משכן", "אלא", "מעתה", "ועשית", "מכסה", "לאהל", "הכי", "נמי", "מכסה", "לא", "איקרי", "אהל", "אלא", "הא", "דבעי", "רבי", "אלעזר", "עור", "בהמה", "טמאה", "מהו", "שיטמא", "באהל", "המת", "השתא", "עור", "בהמה", "טהורה", "לא", "מטמא", "עור", "בהמה", "טמאה", "מיבעיא", "שאני", "התם", "דהדר", "אהדריה", "קרא", "דכתיב", "(במדבר", "ד,", "כה)", "ונשאו", "את", "יריעות", "המשכן", "ואת", "אהל", "מועד", "מכסהו", "ומכסה", "התחש", "אשר", "עליו", "מקיש", "עליון", "לתחתון", "מה", "תחתון", "קרוי", "אהל", "אף", "עליון", "קרוי", "אהל:"]

def words : List String := paragraph1 ++ paragraph2
abbrev calledTent (linen included : Bool) := linen || included
abbrev calledTabernacle (curtains beams : Bool) := curtains && !beams

theorem textualCase (i : Bool) :
    ((words.drop 22).take 12 = ["מה", "להלן", "של", "פשתן", "קרוי", "אהל", "אף", "כאן", "של", "פשתן", "קרוי", "אהל"]) ∧
    (calledTent true i = true ∧ (calledTent false i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    ((words.drop 81).take 7 = ["משכן", "קרוי", "משכן", "ואין", "קרשים", "קרויין", "משכן"]) ∧
    (calledTabernacle true false = true ∧ calledTabernacle c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TentLearnedFromTheTabernacle
