import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47b:1–2, 47b:9. Test the answer to the objection for days two through seven. The blessing can be made later if still outstanding. This possibility does not require saying it daily. Rabbi Eliezer ben Yaakov’s comparison with peace offerings requires both priest and owner. In the arrangement described the priest’s hand is below the owner’s. -/
namespace Talmud.DeferredBlessingAndJointWaving
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "זמן", "לא", "ברכת", "המזון", "ותפלה"]
def paragraph2 : List String := ["הכי", "נמי", "מסתברא", "דאי", "ס\"ד", "זמן", "זמן", "כל", "שבעה", "מי", "איכא", "הא", "לא", "קשיא", "דאי", "לא", "בריך", "האידנא", "מברך", "למחר", "או", "ליומא", "אחרינא"]
def paragraph9 : List String := ["מה", "כאן", "כהן", "אף", "להלן", "כהן", "ומה", "להלן", "בעלים", "אף", "כאן", "בעלים", "הא", "כיצד", "כהן", "מניח", "ידו", "תחת", "יד", "בעלים", "ומניף"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph9
def context47ap12 : List String := ["אמרו", "לו", "והלא", "כולן", "מתמעטין", "והולכין", "בשמיני", "אמר", "להן", "שמיני", "רגל", "בפני", "עצמו", "הוא", "שכשם", "ששבעת", "ימי", "החג", "טעונין", "קרבן", "ושיר", "וברכה", "ולינה", "אף", "שמיני", "טעון", "קרבן", "ושיר", "וברכה", "ולינה"]
def context47bp7 : List String := ["ודלמא", "ר\"א", "בן", "יעקב", "היא", "דתניא", "(דברים", "כו,", "ד)", "ולקח", "הכהן", "הטנא", "מידך", "לימד", "על", "הביכורים", "שטעונין", "תנופה", "דברי", "ר\"א", "בן", "יעקב"]
def context47bp8 : List String := ["מ\"ט", "דר\"א", "בן", "יעקב", "אתיא", "יד", "יד", "משלמים", "כתיב", "הכא", "ולקח", "הכהן", "הטנא", "מידך", "וכתיב", "התם", "(ויקרא", "ז,", "ל)", "ידיו", "תביאינה", "את", "אשי", "ה'"]
def due (day : Nat) (said : Bool) := decide (1 ≤ day ∧ day ≤ 7) && !said
def together (priest owner below : Bool) := priest && owner && below
def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-first-fruits» then decide ((context47bp7.drop 18).take 4 = ["דברי", "ר\"א", "בן", "יעקב"]) else
  false

theorem deferred (d : Nat) :
    ((words.drop 0).take 3 = ["מאי", "לאו", "זמן"] ∧
     (words.drop 21).take 6 = ["דאי", "לא", "בריך", "האידנא", "מברך", "למחר"]) ∧
    (((context47ap12.drop 23).take 7 = ["אף", "שמיני", "טעון", "קרבן", "ושיר", "וברכה", "ולינה"]) ∧ (2 ≤ d → d ≤ 7 → due d false = true ∧ due d true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [due]
  omega

theorem twoHands (p o : Bool) :
    (inPassage «eliezer-ben-yaakov-first-fruits» = true ∧
     (words.drop 44).take 7 = ["כהן", "מניח", "ידו", "תחת", "יד", "בעלים", "ומניף"]) ∧
    (((context47bp8.drop 4).take 4 = ["אתיא", "יד", "יד", "משלמים"]) ∧ (together p o true = (p && o) ∧ together p o false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

end Talmud.DeferredBlessingAndJointWaving
