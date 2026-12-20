import VerifiedTalmud.Catalog
/-! 83b:20. Use the stated baraita for old grain and Rabbi Natan and Rabbi Akiva for the two loaves. The test considers validity after the fact and leaves the preferred practice intact. For the two sources being compared both offerings require produce of the land. The next teaching about Rabbi Yosei son of Rabbi Yehuda is outside this comparison. -/
namespace Talmud.GrainAgeAndProvenance
open Catalog

def words : List String := ["עד", "כאן", "לא", "פליגי", "אלא", "בחדש"]
def context83bp19 : List String := ["הכתיב", "(ויקרא", "כג,", "טז)", "חדשה", "האי", "מיבעי", "ליה", "לכדתניא", "רבי", "נתן", "ור'", "עקיבא", "אמרו", "שתי", "הלחם", "הבאות", "מן", "הישן", "כשרות", "ומה", "אני", "מקיים", "חדשה", "שתהא", "חדשה", "לכל", "המנחות"]
def context83bp13 : List String := ["גמ׳", "מתניתין", "דלא", "כי", "האי", "תנא", "דתניא", "עומר", "הבא", "מן", "הישן", "כשר", "שתי", "הלחם", "הבאות", "מן", "הישן", "כשרות", "אלא", "שחיסר", "מצוה"]
def context84ap1 : List String := ["אבל", "בארץ", "לא", "פליגי", "דעומר", "ושתי", "הלחם", "מארץ", "אין", "מחוצה", "לארץ", "לא"]


def admitted (mustBeNew newCrop inLand : Bool) :=
  inLand && (!mustBeNew || newCrop)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context83bp19.drop 9).take 2 = ["רבי", "נתן"]) else
  if p = «rabbi-akiva» then decide ((context83bp19.drop 11).take 2 = ["ור'", "עקיבא"]) else
  false

theorem oldStock (n l : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context83bp13.drop 7).take 5 = ["עומר", "הבא", "מן", "הישן", "כשר"] ∧
     (words.drop 0).take 4 = ["עד", "כאן", "לא", "פליגי"]) ∧
    (admitted true n l ≠ admitted false n l ↔ l = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases l <;> decide

theorem outside (strict n : Bool) :
    ((context84ap1.drop 7).take 5 = ["מארץ", "אין", "מחוצה", "לארץ", "לא"] ∧
     (words.drop 4).take 2 = ["אלא", "בחדש"]) ∧
    (admitted strict n false = false ∧ admitted strict true true = true) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> cases n <;> decide

end Talmud.GrainAgeAndProvenance
