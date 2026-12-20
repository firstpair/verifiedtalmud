import VerifiedTalmud.Catalog
/-! 37a:4. Assign separate positions to exposition, legal decisions, transmitted study and performance in the baraita’s order. The assignments are one-to-one across the four expressions. Rav Yehuda’s general distinction applies personal obligations in either place, while the ordinary land-dependent case changes with location. The separately discussed exceptions are outside this comparison. -/
namespace Talmud.FourPartsOfTheIntroductionToLandLaws
open Catalog

def words : List String := ["מנה\"מ", "דת\"ר", "(דברים", "יב,", "א)", "אלה", "החוקים", "אלו", "המדרשות", "והמשפטים", "אלו", "הדינים", "אשר", "תשמרון", "זו", "משנה", "לעשות", "זו", "מעשה"]
def context37ap3 : List String := ["אמר", "רב", "יהודה", "ה\"ק", "כל", "מצוה", "שהיא", "חובת", "הגוף", "נוהגת", "בין", "בארץ", "בין", "בח\"ל", "חובת", "קרקע", "אינה", "נוהגת", "אלא", "בארץ"]
def context37ap5 : List String := ["בארץ", "יכול", "כל", "המצות", "כולן", "לא", "יהו", "נוהגים", "אלא", "בארץ", "ת\"ל", "(דברים", "יב,", "א)", "כל", "הימים", "אשר", "אתם", "חיים", "על", "האדמה", "אי", "כל", "הימים", "יכול", "יהו", "נוהגים", "בין", "בארץ", "בין", "בח\"ל", "ת\"ל", "בארץ"]
def context37ap6 : List String := ["אחר", "שריבה", "הכתוב", "ומיעט", "צא", "ולמד", "ממה", "שאמור", "בענין", "(דברים", "יב,", "ב)", "אבד", "תאבדון", "את", "כל", "המקומות", "אשר", "עבדו", "שם", "וגו'", "מה", "עבודת", "כוכבים", "מיוחדת", "שהיא", "חובת", "הגוף", "ונוהגת", "בין", "בארץ", "בין", "בחוץ", "לארץ", "אף", "כל", "שהיא", "חובת", "הגוף", "נוהגת", "בין", "בארץ", "בין", "בח\"ל"]


inductive Clause where
  | statutes | judgments | keep | doIt
  deriving DecidableEq
open Clause
def role : Clause → Nat
  | statutes => 0
  | judgments => 1
  | keep => 2
  | doIt => 3
def applies (personal inLand : Bool) := personal || inLand

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context37ap3.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem pairing (a b : Clause) :
    ((words.drop 5).take 7 = ["אלה", "החוקים", "אלו", "המדרשות", "והמשפטים", "אלו", "הדינים"] ∧
     (words.drop 12).take 7 = ["אשר", "תשמרון", "זו", "משנה", "לעשות", "זו", "מעשה"]) ∧
    (role a = role b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem location (p l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context37ap5.drop 14).take 7 = ["כל", "הימים", "אשר", "אתם", "חיים", "על", "האדמה"] ∧
     (context37ap6.drop 26).take 8 = ["חובת", "הגוף", "ונוהגת", "בין", "בארץ", "בין", "בחוץ", "לארץ"] ∧
     (words.drop 0).take 2 = ["מנה\"מ", "דת\"ר"]) ∧
    ((applies p true ≠ applies p false ↔ p = false) ∧ (applies true l ≠ applies false l ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.FourPartsOfTheIntroductionToLandLaws
