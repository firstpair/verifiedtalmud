import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 46b:5–6, 46b:14. In the challenge to Shmuel, once emergence counts, withdrawal cannot undo it. Whether a ruling on animals transfers to humans is a separate question. On the alternative answer distinguish Rabbi Yoḥanan’s inheritance test from facial identification, whose verse is cited by Abaye or Rav Kahana. The forehead alone separates them. -/
namespace Talmud.ForeheadAndFacialRecognition
open Catalog

def paragraph5 : List String := ["ומאי", "קמ\"ל", "דכיון", "דמפיק", "ליה", "רישיה", "הוה", "לידה", "תנינא", "הוציא", "ראשו", "אע\"פ", "שהחזירו", "הרי", "זה", "כילוד"]
def paragraph6 : List String := ["וכי", "תימא", "אשמועינן", "בהמה", "וקמ\"ל", "באדם", "דאדם", "מבהמה", "לא", "יליף", "דלית", "לה", "פרוזדור"]
def paragraph14 : List String := ["ואיבעית", "אימא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph14
def context46bp8 : List String := ["הא", "נמי", "תנינא", "יצא", "כדרכו", "משיצא", "רוב", "ראשו", "ואיזהו", "רוב", "ראשו", "משתצא", "פדחתו", "תיובתא", "דשמואל", "תיובתא"]
def context46bp9 : List String := ["אמר", "רבי", "שמעון", "בן", "לקיש", "פדחת", "פוטרת", "בכל", "מקום", "חוץ", "מן", "הנחלה", "מאי", "טעמא", "(דברים", "כא", "יז)", "יכיר", "אמר", "רחמנא", "ור'", "יוחנן", "אמר", "אפי'", "לנחלה"]
def context46bp12 : List String := ["תא", "שמע", "פדחת", "בלא", "פרצוף", "פנים", "פרצוף", "פנים", "בלא", "פדחת", "אין", "מעידין", "עד", "שיהו", "שניהם", "עם", "החוטם", "ואמר", "אביי", "ואיתימא", "רב", "כהנא", "מאי", "קראה", "(ישעיהו", "ג,", "ט)", "הכרת", "פניהם", "ענתה", "בם", "שאני", "עדות", "אשה", "דאחמירו", "בה", "רבנן"]
def context47ap1 : List String := ["יכיר", "לחוד", "והכרת", "פנים", "לחוד"]
def born (head _withdrawn : Bool) := head
def recognized (forehead face nose : Bool) := (forehead,forehead && face && nose)
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context46bp8.drop 13).take 2 = ["תיובתא", "דשמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context46bp9.drop 20).take 5 = ["ור'", "יוחנן", "אמר", "אפי'", "לנחלה"]) else
  if p = «abaye» then decide ((context46bp12.drop 17).take 2 = ["ואמר", "אביי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context46bp12.drop 19).take 3 = ["ואיתימא", "רב", "כהנא"]) else
  false

theorem retraction (pulled : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["הוציא", "ראשו", "אע\"פ", "שהחזירו"] ∧
     (words.drop 22).take 4 = ["דאדם", "מבהמה", "לא", "יליף"]) ∧
    (born true pulled = true ∧ born false pulled = false) := by
  refine ⟨by decide, ?_⟩
  cases pulled <;> decide

theorem twoStandards  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 29).take 2 = ["ואיבעית", "אימא"]) ∧
    (((context47ap1.drop 0).take 5 = ["יכיר", "לחוד", "והכרת", "פנים", "לחוד"]) ∧ (recognized true false false = (true,false) ∧ recognized true true true = (true,true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForeheadAndFacialRecognition
