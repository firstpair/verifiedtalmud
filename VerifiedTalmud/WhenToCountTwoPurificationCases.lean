import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:7–8, 8b:11–12. Let events and days indicate whether their respective thresholds for this offering are met. Even with sufficient events, an involuntary discharge excludes the male case while sufficient days can establish the female one. Start with discharge, childbirth and skin affliction. The discharge tests split, while the same lesion measure applies despite different conduct. A fifth position for the convert in Rabbi Eliezer ben Yaakov’s account is independent of that decision. -/
namespace Talmud.WhenToCountTwoPurificationCases
open Catalog

def paragraph7 : List String := ["גמ׳", "מאי", "שנא", "זב", "וזבה", "דמני", "להון", "בתרין", "משום", "דחלוקה", "טומאתו", "דזב", "לא", "מטמא", "באונס", "וזבה", "לא", "מטמאה", "בראיות", "כבימים"]
def paragraph8 : List String := ["דתניא", "(ויקרא", "טו,", "ב)", "מבשרו", "ולא", "מחמת", "אונסו", "(ומי", "טמא)", "בראיות", "כבימים", "דתניא", "תלה", "הכתוב", "את", "הזכר", "בראיות", "ואת", "הנקבה", "בימים", "וזבה", "מטמאה", "באונס", "ולא", "מטמאה", "בראיות", "כבימים"]
def paragraph11 : List String := ["אם", "כן", "מה", "ת\"ל", "איש", "נתקו", "הכתוב", "מענין", "של", "מעלה", "לענין", "של", "מטה", "לומר", "איש", "פורע", "ופורם", "ואין", "האשה", "פורעת", "ופורמת", "ומותרת", "בתשמיש", "המטה", "שנאמר", "(ויקרא", "יד,", "ח)", "וישב", "מחוץ", "לאהלו", "שבעת", "ימים", "ולא", "מחוץ", "לאהלה"]
def paragraph12 : List String := ["הלכך", "נמנינהו", "בתרין", "זב", "וזבה", "עיקר", "טומאתן", "חלוקה", "מצורע", "ומצורעת", "אין", "עיקר", "טומאתן", "חלוקה", "האי", "והאי", "כגריס", "הוא:"]
def context8bp5 : List String := ["ואלו", "הן", "מחוסרי", "כפרה", "הזב", "והזבה", "והיולדת", "והמצורע"]
def context8bp6 : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "גר", "מחוסר", "כפרה", "עד", "שיזרוק", "עליו", "הדם", "נזיר", "ליינו", "ותגלחתו", "וטומאתו:"]
def context8bp9 : List String := ["מצורע", "ומצורעת", "נמי", "חלוקה", "טומאתן", "דמצורע", "טעון", "פריעה", "ופרימה", "דכתיב", "(ויקרא", "יג,", "מה)", "בגדיו", "יהיו", "פרומים", "וראשו", "יהיה", "פרוע", "ואסור", "בתשמיש", "המטה"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph11 ++ paragraph12

def maleCriterion (involuntary events : Bool) := !involuntary && events
def femaleCriterion (days : Bool) := days
def tally (splitFlow splitSkin includeConvert : Bool) :=
  3 + splitFlow.toNat + splitSkin.toNat + includeConvert.toNat

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-convert» then decide ((context8bp6.drop 0).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  false

theorem differentOnsets (i d : Bool) :
    ((context8bp5.drop 4).take 4 = ["הזב", "והזבה", "והיולדת", "והמצורע"] ∧
     (words.drop 1).take 7 = ["מאי", "שנא", "זב", "וזבה", "דמני", "להון", "בתרין"] ∧
     (words.drop 33).take 8 = ["תלה", "הכתוב", "את", "הזכר", "בראיות", "ואת", "הנקבה", "בימים"]) ∧
    ((maleCriterion i true = false ∧ femaleCriterion d = true) ↔ i = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases d <;> decide

theorem oneMeasure (c : Bool) :
    ((context8bp5.drop 4).take 4 = ["הזב", "והזבה", "והיולדת", "והמצורע"] ∧
     (context8bp9.drop 0).take 5 = ["מצורע", "ומצורעת", "נמי", "חלוקה", "טומאתן"] ∧
     inPassage «eliezer-ben-yaakov-convert» = true ∧
     (context8bp6.drop 5).take 3 = ["גר", "מחוסר", "כפרה"] ∧
     (words.drop 62).take 7 = ["איש", "פורע", "ופורם", "ואין", "האשה", "פורעת", "ופורמת"] ∧
     (words.drop 92).take 10 = ["מצורע", "ומצורעת", "אין", "עיקר", "טומאתן", "חלוקה", "האי", "והאי", "כגריס", "הוא:"]) ∧
    (tally true false c = 4 + c.toNat ∧ tally true true c = tally true false c + 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhenToCountTwoPurificationCases
