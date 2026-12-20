import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.OralAndInscribedLanguages
/-! 33a:9, 33a:10–12, 33a:15–16. Yoḥanan the High Priest and Shimon the Just are the two hearers. Gaskalgas is named in the second report. Allow either a voice intended for communication or the particular multilingual speaker Gabriel to explain the observation. Use the earlier permissive language rule for grace after meals and testimony. Transfer the latter rule to the deposit oath by the paired expressions, keeping comprehension fixed. Record the indispensable act and the extra derivation concerning language as separate coordinates. Only Rabbi Yehuda’s reading of the difference licenses both from this expression. -/
namespace Talmud.GabrielAndTheLanguagesOfOaths
open Catalog

def paragraph9 : List String := ["אי", "בעית", "אימא", "בת", "קול", "שאני", "דלאשמועי", "עבידא", "ואי", "בעית", "אימא", "גבריאל", "הוה", "דאמר", "מר", "בא", "גבריאל", "ולימדו", "שבעים", "לשון"]
def paragraph10 : List String := ["ברכת", "המזון", "דכתיב", "(דברים", "ח,", "י)", "ואכלת", "ושבעת", "וברכת", "את", "ה'", "אלהיך", "בכל", "לשון", "שאתה", "מברך"]
def paragraph11 : List String := ["שבועת", "העדות", "דכתיב", "(ויקרא", "ה,", "א)", "ונפש", "כי", "תחטא", "ושמעה", "קול", "אלה", "בכל", "לשון", "שהיא", "שומעת"]
def paragraph12 : List String := ["שבועת", "הפקדון", "אתיא", "תחטא", "תחטא", "משבועת", "העדות"]
def paragraph15 : List String := ["חליצה", "כיצד", "וכו'", "ורבנן", "האי", "ככה", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לדבר", "שהוא", "מעשה", "מעכב"]
def paragraph16 : List String := ["ור'", "יהודה", "מכה", "ככה", "ורבנן", "כה", "ככה", "לא", "משמע", "להו"]
def context33ap8 : List String := ["ואין", "מלאכי", "השרת", "מכירין", "בלשון", "ארמי", "והתניא", "יוחנן", "כהן", "גדול", "שמע", "ב\"ק", "מבית", "קדש", "הקדשים", "שהוא", "אומר", "נצחו", "טליא", "דאזלו", "לאגחא", "קרבא", "לאנטוכיא", "ושוב", "מעשה", "בשמעון", "הצדיק", "ששמע", "בת", "קול", "מבית", "קדש", "הקדשים", "שהוא", "אומר", "בטילת", "עבידתא", "דאמר", "שנאה", "לאייתאה", "על", "היכלא", "ונהרג", "גסקלגס", "ובטלו", "גזירותיו", "וכתבו", "אותה", "שעה", "וכיוונו", "ובלשון", "ארמי", "היה", "אומר"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph15 ++ paragraph16

open OralAndInscribedLanguages
def heardVoice (purpose multilingual : Bool) := purpose || multilingual
def derivesBoth (distinguishes : Bool) := (true, distinguishes)

def inPassage (p : Person) : Bool :=
  if p = «gabriel» then decide ((words.drop 11).take 2 = ["גבריאל", "הוה"]) else
  if p = «yochanan-the-high-priest» then decide ((context33ap8.drop 7).take 3 = ["יוחנן", "כהן", "גדול"]) else
  if p = «shimon-hatzaddik» then decide ((context33ap8.drop 25).take 2 = ["בשמעון", "הצדיק"]) else
  if p = «gaskalgas» then decide ((context33ap8.drop 42).take 2 = ["ונהרג", "גסקלגס"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 74).take 2 = ["ור'", "יהודה"]) else
  false

theorem alternativeReplies (p m : Bool) :
    (inPassage «gabriel» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     inPassage «shimon-hatzaddik» = true ∧
     inPassage «gaskalgas» = true ∧
     (context33ap8.drop 50).take 4 = ["ובלשון", "ארמי", "היה", "אומר"] ∧
     (words.drop 3).take 5 = ["בת", "קול", "שאני", "דלאשמועי", "עבידא"] ∧
     (words.drop 15).take 5 = ["בא", "גבריאל", "ולימדו", "שבעים", "לשון"]) ∧
    (heardVoice p m = true ∧ (p && m) = false ↔ p ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

theorem twoOaths (understands h : Bool) :
    ((words.drop 32).take 4 = ["בכל", "לשון", "שאתה", "מברך"] ∧
     (words.drop 48).take 4 = ["בכל", "לשון", "שהיא", "שומעת"] ∧
     (words.drop 54).take 5 = ["אתיא", "תחטא", "תחטא", "משבועת", "העדות"]) ∧
    ((understands && usable false h) = understands ∧ (usable false h ≠ usable true h ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases understands <;> cases h <;> decide

theorem oneOrTwoReadings (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 68).take 6 = ["מיבעי", "להו", "לדבר", "שהוא", "מעשה", "מעכב"] ∧
     (words.drop 78).take 6 = ["ורבנן", "כה", "ככה", "לא", "משמע", "להו"]) ∧
    ((derivesBoth d).1 = true ∧ (derivesBoth d = (true,true) ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GabrielAndTheLanguagesOfOaths
