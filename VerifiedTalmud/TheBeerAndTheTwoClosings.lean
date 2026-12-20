import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:10, 12a:11–12, 12a:15. Limit the choices to wine’s own blessing and the general formula used for beer. Either is effective for wine. Both decision rules therefore vindicate the corrected blessing. Read the question as a comparison, leaving its resolution open. A disagreement requires beer and a change in the intended formula. The direction in the question favors the conclusion rule. The two tests share the baraita’s outcomes if both accept the special treatment of light. Rav and Rabbi Yoḥanan’s requirements frame the objection. Rabba bar Ulla’s mention of both times supplies the distinction. The same data on light permit divergent drink rules. -/
namespace Talmud.TheBeerAndTheTwoClosings
open Catalog

def paragraph10 : List String := ["מקום", "שאמרו", "להאריך:", "פשיטא", "היכא", "דקא", "נקיט", "כסא", "דחמרא", "בידיה", "וקסבר", "דשכרא", "הוא", "ופתח", "ומברך", "אדעתא", "דשכרא", "וסיים", "בדחמרא", "יצא", "דאי", "נמי", "אם", "אמר", "שהכל", "נהיה", "בדברו", "יצא", "דהא", "תנן", "על", "כולם", "אם", "אמר", "שהכל", "נהיה", "בדברו", "יצא"]
def paragraph11 : List String := ["אלא", "היכא", "דקא", "נקיט", "כסא", "דשכרא", "בידיה", "וקסבר", "דחמרא", "הוא", "פתח", "ובריך", "אדעתא", "דחמרא", "וסיים", "בדשכרא", "מאי"]
def paragraph12 : List String := ["בתר", "עיקר", "ברכה", "אזלינן", "או", "בתר", "חתימה", "אזלינן"]
def paragraph15 : List String := ["כללו", "של", "דבר", "הכל", "הולך", "אחר", "החתום"]
def context12ap17 : List String := ["הניחא", "לרב", "דאמר", "כל", "ברכה", "שאין", "בה", "הזכרת", "השם", "אינה", "ברכה", "שפיר", "אלא", "לר'", "יוחנן", "דאמר", "כל", "ברכה", "שאין", "בה", "מלכות", "אינה", "ברכה", "מאי", "איכא", "למימר"]
def context12ap18 : List String := ["אלא", "כיון", "דאמר", "רבה", "בר", "עולא", "כדי", "להזכיר", "מדת", "יום", "בלילה", "ומדת", "לילה", "ביום", "כי", "קאמר", "ברכה", "ומלכות", "מעיקרא", "אתרוייהו", "קאמר"]
def context12ap13 : List String := ["ת\"ש", "שחרית", "פתח", "ביוצר", "אור", "וסיים", "במעריב", "ערבים", "לא", "יצא", "פתח", "במעריב", "ערבים", "וסיים", "ביוצר", "אור", "יצא"]
def context12ap14 : List String := ["ערבית", "פתח", "במעריב", "ערבים", "וסיים", "ביוצר", "אור", "לא", "יצא", "פתח", "ביוצר", "אור", "וסיים", "במעריב", "ערבים", "יצא"]
def context12ap16 : List String := ["שאני", "התם", "דקאמר", "ברוך", "יוצר", "המאורות"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph15

def cup (actualWine intendsWine endsWine followsEnd : Bool) :=
  actualWine || !(if followsEnd then endsWine else intendsWine)
def lights (morning _startsMorning closesMorning : Bool) := morning == closesMorning

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context12ap17.drop 1).take 1 = ["לרב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context12ap17.drop 14).take 1 = ["יוחנן"]) else
  if p = «rabbah-bar-ulla» then decide ((context12ap18.drop 2).take 4 = ["דאמר", "רבה", "בר", "עולא"]) else
  false

theorem wine (rule : Bool) :
    ((words.drop 28).take 10 = ["דהא", "תנן", "על", "כולם", "אם", "אמר", "שהכל", "נהיה", "בדברו", "יצא"]) ∧
    (cup true false true rule = true) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

theorem beer (wine initial last : Bool) :
    ((words.drop 43).take 5 = ["דשכרא", "בידיה", "וקסבר", "דחמרא", "הוא"] ∧
     (words.drop 55).take 8 = ["בתר", "עיקר", "ברכה", "אזלינן", "או", "בתר", "חתימה", "אזלינן"]) ∧
    ((cup wine initial last true ≠ cup wine initial last false ↔ wine = false ∧ initial ≠ last) ∧ cup false true false true = true ∧ cup false true false false = false) := by
  refine ⟨by decide, ?_⟩
  cases wine <;> cases initial <;> cases last <;> decide

theorem limits (morning last : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-ulla» = true ∧
     (context12ap13.drop 1).take 4 = ["שחרית", "פתח", "ביוצר", "אור"] ∧
     (context12ap14.drop 0).take 4 = ["ערבית", "פתח", "במעריב", "ערבים"] ∧
     (context12ap16.drop 0).take 6 = ["שאני", "התם", "דקאמר", "ברוך", "יוצר", "המאורות"] ∧
     (words.drop 66).take 4 = ["הכל", "הולך", "אחר", "החתום"]) ∧
    ((lights morning true last = true ↔ morning = last) ∧ lights morning true last = lights morning false last ∧ cup false true false true ≠ cup false true false false) := by
  refine ⟨by decide, ?_⟩
  cases morning <;> cases last <;> decide

end Talmud.TheBeerAndTheTwoClosings
