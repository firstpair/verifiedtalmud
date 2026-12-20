import VerifiedTalmud.Catalog
/-! 37a:1, 37a:3, 37a:4–6, 37a:7, 37a:8–10, 37a:11. The previous discussion of Rabbi Shimon ben Lakish distinguishes personal disqualification of the item from assigning successive grades. Hold the former fixed. The two answers coincide there while diverging on propagation. The problem remains open. The preceding opinions include Rabban Shimon ben Gamliel’s requirement and Rabbi Shimon’s report applying Rabbi Eliezer’s sign. Hold the chosen criterion fixed. The small animal’s isolated extension without return is counted as insufficient here. The prior presumption matters only if no qualifying evidence remains. The discussion tests a proposed identity between imminent death and a carcass. In the terminology argument, taking either condition as sufficient for the name adds precisely the still-living case in danger. This settles terminology alone. The objection proposes a positive command during life and a prohibition after death. Model these as mutually exclusive grounds. Either phase can therefore be restricted without the grounds being the same. The successive objections permit accumulation. Count the positive command with zero, one, or two additional prohibitions. The counts increase strictly even though every model already supplies a ground for exclusion. The following side tests the identification again. Start with a prohibition on fat and add either of the two separately named grounds. Even when both states bar consumption, recording the new ground changes the count. This tests accumulation, leaving the subsequent textual inference to the continuation. -/
namespace Talmud.TwoUncertaintiesAndOverlappingProhibitions
open Catalog

def paragraph1 : List String := ["מאי", "כי", "מהניא", "חבת", "הקדש", "לפסולא", "דגופיה", "אבל", "למימנא", "ביה", "ראשון", "ושני", "לא", "או", "דלמא", "לא", "שנא", "תיקו:"]
def paragraph3 : List String := ["אחד", "בהמה", "דקה", "ואחד", "בהמה", "גסה", "בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה", "שאינה", "אלא", "הוצאת", "נפש", "בלבד", "במה", "דברים", "אמורים", "שהיתה", "בחזקת", "מסוכנת", "אבל", "אם", "היתה", "בחזקת", "בריאה", "אפי'", "אין", "בה", "אחד", "מכל", "הסימנים", "הללו", "כשרה:"]
def paragraph4 : List String := ["גמ׳", "מסוכנת", "ממאי", "דשריא", "וממאי", "תיסק", "אדעתין", "דאסירא", "דכתיב", "(ויקרא", "יא,", "ב)", "זאת", "החיה", "אשר", "תאכלו", "חיה", "אכול", "ושאינה", "חיה", "לא", "תאכל", "והא", "מסוכנת", "אינה", "חיה"]
def paragraph5 : List String := ["מדאמר", "רחמנא", "(דברים", "יד,", "כא)", "נבלה", "לא", "תאכל", "מכלל", "דמסוכנת", "שריא", "דאי", "ס\"ד", "מסוכנת", "אסירא", "השתא", "מחיים", "אסירא", "לאחר", "מיתה", "מיבעי"]
def paragraph6 : List String := ["ודלמא", "היינו", "נבלה", "היינו", "מסוכנת", "לא", "ס\"ד", "דכתיב", "(ויקרא", "יא,", "לט)", "וכי", "ימות", "מן", "הבהמה", "אשר", "היא", "לכם", "לאכלה", "הנוגע", "בנבלתה", "לאחר", "מיתה", "הוא", "דקרייה", "רחמנא", "נבלה", "מחיים", "לא", "אקרי", "נבלה"]
def paragraph7 : List String := ["ודלמא", "לעולם", "אימא", "לך", "היינו", "נבלה", "היינו", "מסוכנת", "מחיים", "בעשה", "לאחר", "מיתה", "בלאו"]
def paragraph8 : List String := ["אלא", "מדאמר", "רחמנא", "(שמות", "כב,", "ל)", "טרפה", "לא", "תאכל", "מכלל", "דמסוכנת", "שריא", "דאי", "ס\"ד", "מסוכנת", "אסירא", "השתא", "מסוכנת", "דלא", "מחסרא", "אסירא", "טרפה", "מיבעיא"]
def paragraph9 : List String := ["ודלמא", "היינו", "טרפה", "היינו", "מסוכנת", "ולעבור", "עליו", "בעשה", "ולא", "תעשה", "א\"כ", "נבלה", "דכתב", "רחמנא", "ל\"ל", "ומה", "מחיים", "קאי", "עלה", "בלאו", "ועשה", "לאחר", "מיתה", "מיבעיא"]
def paragraph10 : List String := ["ודלמא", "היינו", "נבלה", "היינו", "טרפה", "היינו", "מסוכנת", "ולעבור", "עליו", "בשני", "לאוין", "ועשה"]
def paragraph11 : List String := ["אלא", "מהכא", "(ויקרא", "ז,", "כד)", "וחלב", "נבלה", "וחלב", "טרפה", "יעשה", "לכל", "מלאכה", "ואכל", "לא", "תאכלוהו", "ואמר", "מר", "למאי", "הלכתא", "אמרה", "התורה", "יבא", "איסור", "נבלה", "ויחול", "על", "איסור", "חלב", "יבא", "איסור", "טרפה", "ויחול", "על", "איסור", "חלב"]
def context36bp8 : List String := ["אמר", "ליה", "אטו", "ר'", "שמעון", "בן", "לקיש", "לתלות", "קמיבעיא", "ליה", "כי", "קא", "מיבעיא", "ליה", "לשרוף"]
def context37ap2 : List String := ["מתני׳", "השוחט", "את", "המסוכנת", "רשב\"ג", "אומר", "עד", "שתפרכס", "ביד", "וברגל", "ר\"א", "אומר", "דיה", "אם", "זינקה", "אמר", "ר\"ש", "השוחט", "בלילה", "ולמחר", "השכים", "ומצא", "כתלים", "מלאים", "דם", "כשרה", "שזינקה", "וכמדת", "ר\"א", "וחכ\"א", "עד", "שתפרכס", "או", "ביד", "או", "ברגל", "או", "עד", "שתכשכש", "בזנבה"]
def context36bp13 : List String := ["אלא", "מסיפא", "והבשר", "לרבות", "עצים", "ולבונה", "עצים", "ולבונה", "בני", "אכילה", "נינהו", "אלא", "חבת", "הקדש", "מכשרא", "להו", "ומשויא", "להו", "אוכל", "הכא", "נמי", "חבת", "הקדש", "מכשרתה"]
def context37bp1 : List String := ["ואי", "סלקא", "דעתך", "טרפה", "היינו", "מסוכנת", "לכתוב", "רחמנא", "חלב", "נבלה", "יעשה", "לכל", "מלאכה", "וחלב", "טרפה", "לא", "תאכלוהו", "ואנא", "אמינא", "ומה", "מחיים", "אתי", "איסור", "טרפה", "חייל", "אאיסור", "חלב", "לאחר", "מיתה", "מיבעיא"]
def context37bp2 : List String := ["אלא", "מדכתב", "רחמנא", "(ויקרא", "ז,", "כד)", "נבלה", "מכלל", "דטרפה", "לאו", "היינו", "מסוכנת"]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def grades (qualifies extended : Bool) := (qualifies, qualifies && extended)
def evidence (healthy qualifies : Bool) := healthy || qualifies
def calledCarcass (dead : Bool) := dead
def countRules (positive oneBan extraBan : Bool) :=
  positive.toNat + oneBan.toNat + extraBan.toNat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context36bp8.drop 4).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context37ap2.drop 4).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context37ap2.drop 10).take 1 = ["ר\"א"]) else
  if p = «shimon-bar-yochai» then decide ((context37ap2.drop 16).take 1 = ["ר\"ש"]) else
  false

theorem openQuestion (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context36bp13.drop 12).take 4 = ["חבת", "הקדש", "מכשרא", "להו"] ∧
     (words.drop 5).take 13 = ["לפסולא", "דגופיה", "אבל", "למימנא", "ביה", "ראשון", "ושני", "לא", "או", "דלמא", "לא", "שנא", "תיקו:"]) ∧
    ((grades true e).1 = true ∧ (grades true e).2 ≠ (grades true (!e)).2) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem presumption (signs healthy : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 7 = ["בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה"] ∧
     (words.drop 42).take 13 = ["אבל", "אם", "היתה", "בחזקת", "בריאה", "אפי'", "אין", "בה", "אחד", "מכל", "הסימנים", "הללו", "כשרה:"]) ∧
    ((evidence true signs ≠ evidence false signs ↔ signs = false) ∧ evidence healthy false = healthy) := by
  refine ⟨by decide, ?_⟩
  cases signs <;> cases healthy <;> decide

theorem designation (dead danger : Bool) :
    ((words.drop 56).take 3 = ["מסוכנת", "ממאי", "דשריא"] ∧
     (words.drop 86).take 6 = ["נבלה", "לא", "תאכל", "מכלל", "דמסוכנת", "שריא"] ∧
     (words.drop 123).take 6 = ["לאחר", "מיתה", "הוא", "דקרייה", "רחמנא", "נבלה"]) ∧
    (((dead || danger) ≠ calledCarcass dead) ↔ dead = false ∧ danger = true) := by
  refine ⟨by decide, ?_⟩
  cases dead <;> cases danger <;> decide

theorem twoGrounds (dead : Bool) :
    ((words.drop 141).take 5 = ["מחיים", "בעשה", "לאחר", "מיתה", "בלאו"]) ∧
    (countRules (!dead) dead false = 1 ∧ (!dead) ≠ dead) := by
  refine ⟨by decide, ?_⟩
  cases dead <;> decide

theorem cumulative :
    ((words.drop 152).take 3 = ["טרפה", "לא", "תאכל"] ∧
     (words.drop 174).take 5 = ["ולעבור", "עליו", "בעשה", "ולא", "תעשה"] ∧
     (words.drop 200).take 5 = ["ולעבור", "עליו", "בשני", "לאוין", "ועשה"]) ∧
    (0 < countRules true false false ∧ countRules true false false < countRules true true false ∧ countRules true true false < countRules true true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem overlap (additional : Bool) :
    ((context37bp1.drop 19).take 11 = ["ומה", "מחיים", "אתי", "איסור", "טרפה", "חייל", "אאיסור", "חלב", "לאחר", "מיתה", "מיבעיא"] ∧
     (context37bp2.drop 7).take 5 = ["מכלל", "דטרפה", "לאו", "היינו", "מסוכנת"] ∧
     (words.drop 226).take 14 = ["יבא", "איסור", "נבלה", "ויחול", "על", "איסור", "חלב", "יבא", "איסור", "טרפה", "ויחול", "על", "איסור", "חלב"]) ∧
    (countRules false true additional = 1 + additional.toNat ∧ (1 < countRules false true additional ↔ additional = true)) := by
  refine ⟨by decide, ?_⟩
  cases additional <;> decide

end Talmud.TwoUncertaintiesAndOverlappingProhibitions
