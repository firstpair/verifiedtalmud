import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:20, 30b:24–25, 30b:27. Model the temporal clue in Rabbi Simlai’s interpretation of Job using twelve months as a year and whole months only. The arithmetic supports a range, without identifying its subject by arithmetic alone. Read the birth oath with the school of Rabbi Yishmael’s parable of a priest entrusting teruma. The promise concerns preservation. Approval from others supplies no independent evidence that it was kept. One context supplies birth in the psalm. The other provides the proposed link to cutting hair under a vow. Model the dependence of this derivation on both premises, leaving the verbal association as an interpretation. -/
namespace Talmud.MonthsAndTheOathAtBirth
open Catalog

def paragraph20 : List String := ["ואין", "לך", "ימים", "שאדם", "שרוי", "בטובה", "יותר", "מאותן", "הימים", "שנאמר", "(איוב", "כט,", "ב)", "מי", "יתנני", "כירחי", "קדם", "כימי", "אלוה", "ישמרני", "ואיזהו", "ימים", "שיש", "בהם", "ירחים", "ואין", "בהם", "שנים", "הוי", "אומר", "אלו", "ירחי", "לידה"]
def paragraph24 : List String := ["ואינו", "יוצא", "משם", "עד", "שמשביעין", "אותו", "שנאמר", "(ישעיהו", "מה,", "כג)", "כי", "לי", "תכרע", "כל", "ברך", "תשבע", "כל", "לשון", "כי", "לי", "תכרע", "כל", "ברך", "זה", "יום", "המיתה", "שנאמר", "(תהלים", "כב,", "ל)", "לפניו", "יכרעו", "כל", "יורדי", "עפר", "תשבע", "כל", "לשון", "זה", "יום", "הלידה", "שנאמר", "(תהלים", "כד,", "ד)", "נקי", "כפים", "ובר", "לבב", "אשר", "לא", "נשא", "לשוא", "נפשו", "ולא", "נשבע", "למרמה"]
def paragraph25 : List String := ["ומה", "היא", "השבועה", "שמשביעין", "אותו", "תהי", "צדיק", "ואל", "תהי", "רשע", "ואפילו", "כל", "העולם", "כולו", "אומרים", "לך", "צדיק", "אתה", "היה", "בעיניך", "כרשע", "והוי", "יודע", "שהקב\"ה", "טהור", "ומשרתיו", "טהורים", "ונשמה", "שנתן", "בך", "טהורה", "היא", "אם", "אתה", "משמרה", "בטהרה", "מוטב", "ואם", "לאו", "הריני", "נוטלה", "ממך"]
def paragraph27 : List String := ["א\"ר", "אלעזר"]
def context30bp18 : List String := ["דרש", "רבי", "שמלאי", "למה", "הולד", "דומה", "במעי", "אמו", "לפנקס", "שמקופל", "ומונח", "ידיו", "על", "שתי", "צדעיו", "שתי", "אציליו", "על", "ב'", "ארכובותיו", "וב'", "עקביו", "על", "ב'", "עגבותיו", "וראשו", "מונח", "לו", "בין", "ברכיו", "ופיו", "סתום", "וטבורו", "פתוח", "ואוכל", "ממה", "שאמו", "אוכלת", "ושותה", "ממה", "שאמו", "שותה", "ואינו", "מוציא", "רעי", "שמא", "יהרוג", "את", "אמו", "וכיון", "שיצא", "לאויר", "העולם", "נפתח", "הסתום", "ונסתם", "הפתוח", "שאלמלא", "כן", "אינו", "יכול", "לחיות", "אפילו", "שעה", "אחת"]
def context30bp26 : List String := ["תנא", "דבי", "ר'", "ישמעאל", "משל", "לכהן", "שמסר", "תרומה", "לעם", "הארץ", "ואמר", "לו", "אם", "אתה", "משמרה", "בטהרה", "מוטב", "ואם", "לאו", "הריני", "שורפה", "לפניך"]
def context31ap1 : List String := ["מאי", "קרא", "(תהלים", "עא,", "ו)", "ממעי", "אמי", "אתה", "גוזי", "מאי", "משמע", "דהאי", "גוזי", "לישנא", "דאשתבועי", "הוא", "דכתיב", "(ירמיהו", "ז,", "כט)", "גזי", "נזרך", "והשליכי"]
def words : List String := paragraph20 ++ paragraph24 ++ paragraph25 ++ paragraph27

def monthsOnly (m : Nat) : Prop := 0 < m ∧ m / 12 = 0
def kept (guarded praised : Bool) := guarded && (praised || !praised)
def reading (birth vowLink : Bool) := birth && vowLink

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simlai» then decide ((context30bp18.drop 0).take 3 = ["דרש", "רבי", "שמלאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context30bp26.drop 3).take 3 = ["ישמעאל", "משל", "לכהן"]) else
  if p = «rabbi-elazar-unspecified-bavli» then decide ((words.drop 132).take 2 = ["א\"ר", "אלעזר"]) else
  false

theorem unit (m : Nat) :
    (inPassage «rabbi-simlai» = true ∧
     (words.drop 20).take 8 = ["ואיזהו", "ימים", "שיש", "בהם", "ירחים", "ואין", "בהם", "שנים"]) ∧
    (monthsOnly m ↔ 1 ≤ m ∧ m < 12) := by
  refine ⟨by decide, ?_⟩
  unfold monthsOnly
  omega

theorem praise (g p : Bool) :
    (inPassage «rabbi-simlai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 68).take 6 = ["תשבע", "כל", "לשון", "זה", "יום", "הלידה"] ∧
     (words.drop 100).take 8 = ["ואפילו", "כל", "העולם", "כולו", "אומרים", "לך", "צדיק", "אתה"] ∧
     (words.drop 122).take 5 = ["אם", "אתה", "משמרה", "בטהרה", "מוטב"]) ∧
    (kept g p = kept g (!p) ∧ (kept g p = true ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

theorem verbalLink (b v : Bool) :
    (inPassage «rabbi-elazar-unspecified-bavli» = true ∧
     (context31ap1.drop 5).take 4 = ["ממעי", "אמי", "אתה", "גוזי"] ∧
     (context31ap1.drop 20).take 3 = ["גזי", "נזרך", "והשליכי"] ∧
     (words.drop 132).take 2 = ["א\"ר", "אלעזר"]) ∧
    (reading b v = false ↔ b = false ∨ v = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases v <;> decide

end Talmud.MonthsAndTheOathAtBirth
