import VerifiedTalmud.Catalog
/-! 44b:11, 44b:12. The local context already excludes a minor from this penalty. The answer uses the full spelling here to interpret the shorter form elsewhere as potentially inclusive. Test only the proposed lexical distinction. Hold the alleged act at the father’s house fixed. The location when testimony arrives separates the first two outcomes. In the third, subsequent maturity supplies a separate disposition. The next objection tests this last premise. -/
namespace Talmud.SpellingAndThreeCircumstances
open Catalog

def paragraph11 : List String := ["אלא", "כאן", "נערה", "הא", "כל", "מקום", "שנאמר", "נער", "אפילו", "קטנה", "במשמע"]
def paragraph12 : List String := ["תני", "שילא", "שלש", "מדות", "בנערה", "באו", "לה", "עדים", "בבית", "חמיה", "שזינתה", "בבית", "אביה"]
def context44bp10 : List String := ["מתקיף", "לה", "רב", "אחא", "בר", "אבא", "טעמא", "דכתיב", "בה", "הנערה", "הא", "לאו", "הכי", "הוה", "אמינא", "אפילו", "קטנה", "הא", "כתיב", "(דברים", "כב,", "כ)", "ואם", "אמת", "היה", "הדבר", "הזה", "לא", "נמצאו", "בתולים", "לנערה", "והוציאו", "את", "הנערה", "אל", "פתח", "בית", "אביה", "וסקלוה", "וקטנה", "לאו", "בת", "עונשין", "היא"]
def context45ap1 : List String := ["סוקלין", "אותה", "על", "פתח", "בית", "אביה", "כלומר", "ראו", "גידולים", "שגידלתם", "באו", "לה", "עדים", "בבית", "אביה", "שזינתה", "בבית", "אביה", "סוקלין", "אותה", "על", "פתח", "שער", "העיר", "סרחה", "ולבסוף", "בגרה", "תידון", "בחנק"]
def words : List String := paragraph11 ++ paragraph12

inductive Disposition where
  | house | gate | later
  deriving DecidableEq
open Disposition
def fits (full minor : Bool) := !full || !minor
def category (matured atInLaws : Bool) :=
  if matured then later else if atInLaws then house else gate

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-abba» then decide ((context44bp10.drop 2).take 4 = ["רב", "אחא", "בר", "אבא"]) else
  if p = «rabbi-sheila» then decide ((words.drop 11).take 2 = ["תני", "שילא"]) else
  false

theorem spelling (m : Bool) :
    (inPassage «rav-aha-b-abba» = true ∧
     (context44bp10.drop 39).take 5 = ["וקטנה", "לאו", "בת", "עונשין", "היא"] ∧
     (words.drop 1).take 10 = ["כאן", "נערה", "הא", "כל", "מקום", "שנאמר", "נער", "אפילו", "קטנה", "במשמע"]) ∧
    (fits true m ≠ fits false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem three (m h : Bool) :
    (inPassage «rabbi-sheila» = true ∧
     (context45ap1.drop 2).take 4 = ["על", "פתח", "בית", "אביה"] ∧
     (context45ap1.drop 20).take 4 = ["על", "פתח", "שער", "העיר"] ∧
     (context45ap1.drop 24).take 5 = ["סרחה", "ולבסוף", "בגרה", "תידון", "בחנק"] ∧
     (words.drop 11).take 13 = ["תני", "שילא", "שלש", "מדות", "בנערה", "באו", "לה", "עדים", "בבית", "חמיה", "שזינתה", "בבית", "אביה"]) ∧
    ((category m true ≠ category m false ↔ m = false) ∧ (category m h = later ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

end Talmud.SpellingAndThreeCircumstances
