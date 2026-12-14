import VerifiedTalmud.Catalog
/-! 16a:14–17. A rainbow, a Nasi and the priests while they bless with the explicit Name. The count is of witnesses named in each view: two accompanying angels for Rabbi Zerika, one soul for the Sages. -/
namespace Talmud.EyesDimmedAndWitnessesWithin
open Catalog

def paragraph14 : List String := ["דרש", "ר'", "יהודה", "ברבי", "נחמני", "מתורגמניה", "דריש", "לקיש", "כל", "המסתכל", "בג'", "דברים", "עיניו", "כהות", "בקשת", "ובנשיא", "ובכהנים", "בקשת", "דכתיב", "כמראה", "הקשת", "אשר", "יהיה", "בענן", "ביום", "הגשם", "הוא", "מראה", "דמות", "כבוד", "ה'", "בנשיא", "דכתיב", "(במדבר", "כז,", "כ)", "ונתת", "מהודך", "עליו", "המסתכל", "בכהנים", "בזמן", "שבהמ\"ק", "קיים", "שהיו", "עומדין", "על", "דוכנן", "ומברכין", "את", "ישראל", "בשם", "המפורש"]
def paragraph15 : List String := ["דרש", "ר'", "יהודה", "ברבי", "נחמני", "מתורגמניה", "דריש", "לקיש", "מאי", "דכתיב", "(מיכה", "ז,", "ה)", "אל", "תאמינו", "ברע", "אל", "תבטחו", "באלוף", "אם", "יאמר", "לך", "יצר", "הרע", "חטוא", "והקב\"ה", "מוחל", "אל", "תאמן", "(שנא')", "אל", "תאמן", "ברע", "ואין", "רע", "אלא", "יצר", "הרע", "שנאמר", "(בראשית", "ח,", "כא)", "כי", "יצר", "לב", "האדם", "רע"]
def paragraph16 : List String := ["ואין", "אלוף", "אלא", "הקב\"ה", "שנאמר", "(ירמיהו", "ג,", "ד)", "אלוף", "נעורי", "אתה", "שמא", "תאמר", "מי", "מעיד", "בי", "אבני", "ביתו", "וקורות", "ביתו", "של", "אדם", "הם", "מעידין", "בו", "שנאמר", "(חבקוק", "ב,", "יא)", "כי", "אבן", "מקיר", "תזעק", "וכפיס", "מעץ", "יעננה"]
def paragraph17 : List String := ["וחכ\"א", "נשמתו", "של", "אדם", "מעידה", "בו", "שנאמר", "(מיכה", "ז,", "ה)", "משכבת", "חיקך", "שמור", "פתחי", "פיך", "אי", "זו", "היא", "דבר", "ששוכבת", "בחיקו", "של", "אדם", "הוי", "אומר", "זו", "נשמה", "ר'", "זריקא", "אמר", "שני", "מלאכי", "השרת", "המלוין", "אותו", "הן", "מעידין", "בו", "שנאמר", "(תהלים", "צא,", "יא)", "כי", "מלאכיו", "יצוה", "לך", "לשמרך", "בכל", "דרכיך", "(וחכ\"א)", "אבריו", "של", "אדם", "מעידין", "בו", "שנאמר", "(ישעיהו", "מג,", "יב)", "ואתם", "עדי", "נאם", "ה'", "ואני", "אל:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev witnessesWithin (angelsView soulView : Bool) : Nat := (if angelsView then 2 else 0) + (if soulView then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «jehudah-b-nahman» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 1 = ["לקיש"]) else
  if p = «rabbi-zerika» then decide ((words.drop 164).take 1 = ["זריקא"]) else
  false

theorem textualCase (rainbow nasi priests : Nat) :
    (inPassage «jehudah-b-nahman» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (words.drop 14).take 3 = ["בקשת", "ובנשיא", "ובכהנים"]) ∧
    (rainbow = 1 → nasi = 1 → priests = 1 → rainbow + nasi + priests = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «jehudah-b-nahman» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (words.drop 166).take 8 = ["שני", "מלאכי", "השרת", "המלוין", "אותו", "הן", "מעידין", "בו"]) ∧
    (witnessesWithin true false = 2 ∧ witnessesWithin false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EyesDimmedAndWitnessesWithin
