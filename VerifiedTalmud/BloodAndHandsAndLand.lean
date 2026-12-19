import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:1–3, 36b:7, 36b:8. Distinguish receipt of blood and the cases with explicit priests such as Eleazar. For the bird infer priestly service from the flock’s sprinkling and the stricter opening rite of pinching. In the exchange with Rabbi Yoshiya of that generation, the comparison by palm carries over the joint waving of the priest and owner. Neither alone satisfies it. Before considering specific exceptions, compare one commandment inside and outside the land. The difference detects dependence on the land. -/
namespace Talmud.BloodAndHandsAndLand
open Catalog

def paragraph1 : List String := ["והקריבו", "זו", "קבלת", "הדם:"]
def paragraph2 : List String := ["והזאות:", "הזאה", "דהיכא", "אי", "דפרה", "אלעזר", "כתוב", "בה", "אי", "דפנים", "(ויקרא", "ד,", "ג)", "הכהן", "המשיח", "כתוב", "בה", "אלא", "הזאה", "דבן", "עוף"]
def paragraph3 : List String := ["דאתיא", "בק\"ו", "מבן", "צאן", "ומה", "בן", "צאן", "שלא", "קבע", "לו", "כהן", "לשחיטתו", "קבע", "לו", "כהן", "להזאתו", "בן", "עוף", "שקבע", "לו", "כהן", "למליקתו", "אינו", "דין", "שיקבע", "לו", "להזאתו"]
def paragraph7 : List String := ["אשכחן", "סוטה", "נזירה", "מנלן", "אתיא", "כף", "כף", "מסוטה"]
def paragraph8 : List String := ["מתני׳", "כל", "מצוה", "שהיא", "תלויה", "בארץ", "אינה", "נוהגת", "אלא", "בארץ", "ושאינה", "תלויה", "בארץ", "נוהגת", "בין", "בארץ", "בין", "בחוצה", "לארץ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph7 ++ paragraph8
def context36ap22 : List String := ["הקבלות", "דכתיב", "(ויקרא", "א,", "ה)", "והקריבו", "בני", "אהרן", "ואמר", "מר"]
def context36bp2 : List String := ["והזאות:", "הזאה", "דהיכא", "אי", "דפרה", "אלעזר", "כתוב", "בה", "אי", "דפנים", "(ויקרא", "ד,", "ג)", "הכהן", "המשיח", "כתוב", "בה", "אלא", "הזאה", "דבן", "עוף"]
def context36bp4 : List String := ["חוץ", "ממנחת", "סוטה", "ונזירה", "א\"ל", "רבי", "אליעזר", "לרבי", "יאשיה", "דדריה", "לא", "תיתיב", "אכרעך", "עד", "דאמרת", "לי", "להא", "שמעתתא", "מנין", "למנחת", "סוטה", "שטעונה", "תנופה", "מנלן", "בגופה", "כתיב", "(במדבר", "ה,", "כה)", "והניף", "את", "המנחה", "אלא", "תנופה", "בבעלים", "מנלן"]
def context36bp6 : List String := ["מה", "כאן", "כהן", "אף", "להלן", "כהן", "מה", "להלן", "בעלים", "אף", "כאן", "בעלים", "הא", "כיצד", "כהן", "מכניס", "ידו", "תחת", "יד", "בעלים", "ומניף"]
def priestRequired (lesserSprinkling stricterOpening : Bool) := lesserSprinkling && stricterOpening
def waved (priest owner : Bool) := priest && owner
def applies (land inside : Bool) := !land || inside
def inPassage (p : Person) : Bool :=
  if p = «elazar» then decide ((context36bp2.drop 5).take 3 = ["אלעזר", "כתוב", "בה"]) else
  if p = «rabbi-yoshiya-of-his-generation» then decide ((context36bp4.drop 7).take 3 = ["לרבי", "יאשיה", "דדריה"]) else
  false

theorem bird  :
    (inPassage «elazar» = true ∧
     (words.drop 0).take 4 = ["והקריבו", "זו", "קבלת", "הדם:"] ∧
     (words.drop 21).take 4 = ["אלא", "הזאה", "דבן", "עוף"] ∧
     (words.drop 41).take 6 = ["בן", "עוף", "שקבע", "לו", "כהן", "למליקתו"]) ∧
    (((context36ap22.drop 5).take 3 = ["והקריבו", "בני", "אהרן"]) ∧ (priestRequired true true = true ∧ priestRequired false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem palm (p : Bool) :
    (inPassage «rabbi-yoshiya-of-his-generation» = true ∧
     (words.drop 56).take 4 = ["אתיא", "כף", "כף", "מסוטה"]) ∧
    (((context36bp6.drop 14).take 7 = ["כהן", "מכניס", "ידו", "תחת", "יד", "בעלים", "ומניף"]) ∧ (waved p false = false ∧ waved false p = false ∧ waved true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem location (land : Bool) :
    ((words.drop 61).take 5 = ["כל", "מצוה", "שהיא", "תלויה", "בארץ"]) ∧
    (applies land true ≠ applies land false ↔ land = true) := by
  refine ⟨by decide, ?_⟩
  cases land <;> decide

end Talmud.BloodAndHandsAndLand
