import VerifiedTalmud.Catalog
/-! 22a:7, 22a:10–14, 22a:17–19. Assume full immersion otherwise suffices, setting aside the separate basket disagreement of Rava and Rabbi Ila and its tannaitic parallel with Abba Shaul. In the water-connection test an impure outer vessel itself undergoing immersion makes the width immaterial. Suppose imitation occurs. Accepting the produce would then require the safeguard. Refusal removes that risk and avoids the specified conflict just if another recipient is available, as argued for teruma. The following lines attribute concern for hostility to Rabbi Yosei and apply it through Rav Pappa. In Beit Shammai’s answer the concession protects the owner’s food, drink and earthenware. A reusable vessel with consequences for a subsequent borrower differs. Compare this test with Beit Hillel’s initial position. -/
namespace Talmud.ImmersionAndTheCostOfRefusal
open Catalog

def paragraph7 : List String := ["והני", "מילי", "בכלי", "טהור", "אבל", "בכלי", "טמא", "מיגו", "דסלקא", "טבילה", "לכוליה", "גופיה", "דמנא", "סלקא", "להו", "נמי", "לכלים", "דאית", "ביה"]
def paragraph10 : List String := ["אי", "הכי", "תרומה", "נמי", "למאן", "קאמרינן", "חברים", "חברים", "מידע", "ידעי"]
def paragraph11 : List String := ["א\"ה", "קודש", "נמי", "חזי", "ליה", "ע\"ה", "ואזיל", "מטביל"]
def paragraph12 : List String := ["תרומה", "נמי", "חזי", "ליה", "ע\"ה", "ואזיל", "מטביל", "לא", "מקבלינן", "מינייהו"]
def paragraph13 : List String := ["קודש", "נמי", "לא", "נקביל", "מינייהו", "הויא", "ליה", "איבה"]
def paragraph14 : List String := ["תרומה", "נמי", "הויא", "ליה", "איבה", "לא", "איכפת", "ליה", "דאזיל", "יהיב", "ליה", "לכהן", "עם", "הארץ", "חבריה"]
def paragraph17 : List String := ["וניחוש", "לשאלה"]
def paragraph18 : List String := ["דתנן", "כלי", "חרס", "מציל", "על", "הכל", "דברי", "ב\"ה", "ב\"ש", "אומרים", "אינו", "מציל", "אלא", "על", "אוכלים", "ועל", "המשקים", "ועל", "כלי", "חרס"]
def paragraph19 : List String := ["אמרו", "להם", "ב\"ה", "לב\"ש", "מפני", "מה", "אמרו", "ב\"ש", "מפני", "שהוא", "טמא", "ע\"ג", "ע\"ה", "ואין", "כלי", "טמא", "חוצץ", "אמרו", "להם", "ב\"ה", "והלא", "טיהרתם", "אוכלין", "ומשקין", "שבתוכו", "אמרו", "להם", "בית", "שמאי", "כשטיהרנו", "אוכלין", "ומשקין", "שבתוכו"]
def context22ap9 : List String := ["והא", "דרבא", "ודר'", "אילא", "תנאי", "היא", "דתניא", "סל", "וגרגותני", "שמילאן", "כלים", "והטבילן", "בין", "לקודש", "בין", "לתרומה", "טהורין", "אבא", "שאול", "אומר", "לתרומה", "אבל", "לא", "לקודש"]
def context22ap3 : List String := ["מאי", "איכא", "בין", "דרבא", "לדר'", "אילא"]
def context22ap15 : List String := ["ומאן", "תנא", "דחייש", "לאיבה", "רבי", "יוסי", "היא", "דתניא", "א\"ר", "יוסי", "מפני", "מה", "הכל", "נאמנין", "על", "טהרת", "יין", "ושמן", "כל", "ימות", "השנה", "כדי", "שלא", "יהא", "כל", "אחד", "ואחד", "הולך", "ובונה", "במה", "לעצמו", "ושורף", "פרה", "אדומה", "לעצמו"]
def context22ap16 : List String := ["אמר", "רב", "פפא", "כמאן", "מקבלינן", "האידנא", "סהדותא", "מע\"ה", "כמאן", "כרבי", "יוסי"]
def context22ap8 : List String := ["דתנן", "כלים", "שמילאן", "כלים", "והטבילן", "הרי", "אלו", "טהורין", "ואם", "לא", "טבל", "מים", "המעורבים", "עד", "שיהיו", "מעורבין", "כשפופרת", "הנוד", "מאי", "קאמר", "ואם", "לא", "טבל", "ה\"ק", "ואם", "אינו", "צריך", "להטבילו", "ומים", "המעורבין", "עד", "שיהו", "מעורבין", "כשפופרת", "הנוד"]
def context22bp1 : List String := ["לעצמו", "טהרנו"]
def context22bp2 : List String := ["אבל", "נטהר", "את", "הכלי", "שטהרתו", "לך", "ולו"]
def words : List String := paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph17 ++ paragraph18 ++ paragraph19

def effective (outerNeeds wide : Bool) := outerNeeds || wide
def conflict (refused alternative : Bool) := refused && !alternative
def safeguard (copies accepted : Bool) := copies && accepted
def shield (others shammai : Bool) := !(others && shammai)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context22ap9.drop 1).take 1 = ["דרבא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((context22ap3.drop 4).take 2 = ["לדר'", "אילא"]) else
  if p = «abba-shaul» then decide ((context22ap9.drop 17).take 2 = ["אבא", "שאול"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context22ap15.drop 4).take 2 = ["רבי", "יוסי"]) else
  if p = «rav-pappa» then decide ((context22ap16.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem opening (needs width : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «abba-shaul» = true ∧
     (context22ap8.drop 30).take 5 = ["עד", "שיהו", "מעורבין", "כשפופרת", "הנוד"] ∧
     (words.drop 5).take 14 = ["בכלי", "טמא", "מיגו", "דסלקא", "טבילה", "לכוליה", "גופיה", "דמנא", "סלקא", "להו", "נמי", "לכלים", "דאית", "ביה"]) ∧
    ((effective needs true ≠ effective needs false ↔ needs = false) ∧ effective true width = true) := by
  refine ⟨by decide, ?_⟩
  cases needs <;> cases width <;> decide

theorem alternatives (accept alt : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 26).take 3 = ["חברים", "מידע", "ידעי"] ∧
     (words.drop 32).take 5 = ["חזי", "ליה", "ע\"ה", "ואזיל", "מטביל"] ∧
     (words.drop 44).take 3 = ["לא", "מקבלינן", "מינייהו"] ∧
     (words.drop 52).take 3 = ["הויא", "ליה", "איבה"] ∧
     (words.drop 63).take 7 = ["דאזיל", "יהיב", "ליה", "לכהן", "עם", "הארץ", "חבריה"]) ∧
    ((¬ (safeguard true accept = true) ∧ conflict (!accept) alt = false) ↔ accept = false ∧ alt = true) := by
  refine ⟨by decide, ?_⟩
  cases accept <;> cases alt <;> decide

theorem loans (shared : Bool) :
    ((context22bp1.drop 0).take 2 = ["לעצמו", "טהרנו"] ∧
     (context22bp2.drop 0).take 7 = ["אבל", "נטהר", "את", "הכלי", "שטהרתו", "לך", "ולו"] ∧
     (words.drop 70).take 2 = ["וניחוש", "לשאלה"] ∧
     (words.drop 82).take 10 = ["אינו", "מציל", "אלא", "על", "אוכלים", "ועל", "המשקים", "ועל", "כלי", "חרס"] ∧
     (words.drop 105).take 4 = ["ואין", "כלי", "טמא", "חוצץ"]) ∧
    ((shield shared true ≠ shield shared false ↔ shared = true) ∧ shield false true = true) := by
  refine ⟨by decide, ?_⟩
  cases shared <;> decide

end Talmud.ImmersionAndTheCostOfRefusal
