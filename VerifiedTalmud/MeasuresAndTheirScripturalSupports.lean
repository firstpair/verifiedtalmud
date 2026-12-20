import VerifiedTalmud.Catalog
/-! 6a:1, 6a:2, 6a:5–8, 6a:9. In the discussion of measures transmitted by Rav Ḥiyya bar Ashi from Rav and related to the verse by Rav Ḥanin, use the stated wheat meal as a parameter. The person’s immediate status is fixed. Only clothing worn on entry is subject to this delay. At the barley measure test contact and carrying against an additional proposed route of sharing a tent. Compare Rav Ḥanin’s use of the verse with the tradition cited by Rav Ḥiyya bar Ashi from Rav. Given at least two exceptional classes and a strict majority, derive a lower bound without counting this list as the entire universe. Rabba bar bar Ḥana fixes the one- and three-hair cases and leaves two open. The two extensions below preserve both endpoints and differ at the middle alone. -/
namespace Talmud.MeasuresAndTheirScripturalSupports
open Catalog

def paragraph1 : List String := ["היה", "לבוש", "כליו", "וסנדליו", "ברגליו", "וטבעותיו", "באצבעותיו", "הוא", "טמא", "מיד", "והן", "טהורים", "עד", "שישהה", "בכדי", "אכילת", "פרס", "פת", "חטין", "ולא", "פת", "שעורין", "מיסב", "ואוכל", "בליפתן"]
def paragraph2 : List String := ["שעורה", "דתנן", "עצם", "כשעורה", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"]
def paragraph5 : List String := ["רמון", "דתנן", "כל", "כלי", "בעלי", "בתים", "שיעורן", "כרמונים"]
def paragraph6 : List String := ["(דברים", "ח,", "ח)", "ארץ", "זית", "שמן", "(ודבש)", "ארץ", "שכל", "שיעוריה", "כזיתים", "כל", "שיעוריה", "סלקא", "דעתך", "הא", "איכא", "הני", "דאמרינן", "אלא", "אימא", "שרוב", "שיעוריה", "כזיתים"]
def paragraph7 : List String := ["דבש", "ככותבת", "הגסה", "ביום", "הכפורים"]
def paragraph8 : List String := ["אלמא", "דאורייתא", "נינהו", "ותסברא", "שיעורין", "מי", "כתיבי", "אלא", "הלכתא", "נינהו", "וקרא", "אסמכתא", "בעלמא", "הוא"]
def paragraph9 : List String := ["חציצין", "דאורייתא", "נינהו", "דכתיב", "(ויקרא", "יד,", "ט)", "ורחץ", "(את", "בשרו)", "במים", "שלא", "יהא", "דבר", "חוצץ", "בינו", "לבין", "המים"]
def context5bp15 : List String := ["חטה", "לבית", "המנוגע", "דתנן", "הנכנס", "לבית", "המנוגע", "וכליו", "על", "כתפיו", "וסנדליו", "וטבעותיו", "בידו", "הוא", "והן", "טמאין", "מיד"]
def context5bp14 : List String := ["שיעורין", "דאורייתא", "נינהו", "דכתיב", "(דברים", "ח,", "ח)", "ארץ", "חטה", "ושעורה", "וגפן", "ותאנה", "ורמון", "ארץ", "זית", "שמן", "ודבש", "ואמר", "רב", "חנין", "כל", "הפסוק", "הזה", "לשיעורין", "נאמר"]
def context5bp13 : List String := ["אלא", "לרבי", "יהודה", "הלכתא", "גמירי", "לה", "דאמר", "ר'", "חייא", "בר", "אשי", "אמר", "רב", "שיעורין", "חציצין", "ומחיצין", "הלכה", "למשה", "מסיני"]
def context6ap10 : List String := ["כי", "אתאי", "הלכתא", "לשערו", "כדרבה", "בר", "בר", "חנה", "דאמר", "רבה", "בר", "בר", "חנא", "נימא", "אחת", "קשורה", "חוצצת", "שלש", "אינן", "חוצצות", "שתים", "איני", "יודע"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

def affectsClothing (worn : Bool) (time meal : Nat) :=
  !worn || decide (meal ≤ time)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((context5bp14.drop 18).take 2 = ["רב", "חנין"]) else
  if p = «rav-chiya-b-ashi» then decide ((context5bp13.drop 8).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((context5bp13.drop 11).take 3 = ["אמר", "רב", "שיעורין"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((context6ap10.drop 8).take 5 = ["דאמר", "רבה", "בר", "בר", "חנא"]) else
  false

theorem wornOrCarried (t m : Nat) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (context5bp15.drop 4).take 6 = ["הנכנס", "לבית", "המנוגע", "וכליו", "על", "כתפיו"] ∧
     (words.drop 0).take 7 = ["היה", "לבוש", "כליו", "וסנדליו", "ברגליו", "וטבעותיו", "באצבעותיו"] ∧
     (words.drop 12).take 7 = ["עד", "שישהה", "בכדי", "אכילת", "פרס", "פת", "חטין"]) ∧
    (affectsClothing false t m ≠ affectsClothing true t m ↔ t < m) := by
  refine ⟨by decide, ?_⟩
  simp [affectsClothing] <;> omega

theorem barleyMeasure (touch carry tent : Bool) :
    ((words.drop 27).take 8 = ["עצם", "כשעורה", "מטמא", "במגע", "ובמשא", "ואינו", "מטמא", "באהל"]) ∧
    ((touch || carry || tent) ≠ (touch || carry) ↔ tent = true ∧ touch = false ∧ carry = false) := by
  refine ⟨by decide, ?_⟩
  cases touch <;> cases carry <;> cases tent <;> decide

theorem majorityAndExceptions (olives exceptions : Nat) :
    ((words.drop 37).take 6 = ["כל", "כלי", "בעלי", "בתים", "שיעורן", "כרמונים"] ∧
     (words.drop 62).take 5 = ["אלא", "אימא", "שרוב", "שיעוריה", "כזיתים"] ∧
     (words.drop 67).take 5 = ["דבש", "ככותבת", "הגסה", "ביום", "הכפורים"] ∧
     (words.drop 82).take 4 = ["וקרא", "אסמכתא", "בעלמא", "הוא"]) ∧
    (2 ≤ exceptions → exceptions < olives → 5 ≤ olives + exceptions ∧ olives < olives + exceptions) := by
  refine ⟨by decide, ?_⟩
  omega

theorem whatRemainsOpen (b : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (context6ap10.drop 13).take 10 = ["נימא", "אחת", "קשורה", "חוצצת", "שלש", "אינן", "חוצצות", "שתים", "איני", "יודע"] ∧
     (words.drop 86).take 3 = ["חציצין", "דאורייתא", "נינהו"] ∧
     (words.drop 97).take 7 = ["שלא", "יהא", "דבר", "חוצץ", "בינו", "לבין", "המים"]) ∧
    ((true,b,false) ≠ (true,!b,false) ∧ (true,b,false).2.2 = (true,!b,false).2.2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MeasuresAndTheirScripturalSupports
