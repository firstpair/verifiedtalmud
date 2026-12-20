import VerifiedTalmud.Catalog
/-! 52b:17, 52b:23, 52b:27, 52b:30, 52b:34. Use Rabbi Yoḥanan’s permission concerning subthreshold crumbs. A trained attendant has already removed large ones. Only the conjunction of unremoved large crumbs and an untrained attendant creates the modeled risk. Rav Huna bar Yehuda cites a sequence with the lamp first. Rava distinguishes Rabbi Meir’s report from Rabbi Yehuda’s. Among the four lists only Beit Hillel according to Rabbi Yehuda puts spices immediately before the lamp. Model two proposed points of contention. Rava reads the dispute as one over the time denoted by the verb. Rav Yosef’s objection instead locates it in the singular or plural lights. Rav’s explanation through Rav Yehuda and Rabbi Ḥanina of Sura’s reading concern a gathering presumed idolatrous. With only the stated grounds a flame can have a separate defect. The cultic ground extends to both. Following Rav Naḥman bar Yitzḥak, exclude only forbidden labor in this test. Compare rejecting every use with rejecting transgression alone. A lamp used solely for permitted care separates the two. -/
namespace Talmud.FromSweepingToTheRestedLight
open Catalog

def paragraph17 : List String := ["בש\"א", "מכבדין", "וכו':"]
def paragraph23 : List String := ["בש\"א", "נר", "ומזון", "וכו':"]
def paragraph27 : List String := ["בש\"א", "שברא", "כו':"]
def paragraph30 : List String := ["אין", "מברכין", "כו':", "בשלמא", "נר", "משום", "דלא", "שבת", "אלא", "בשמים", "מ\"ט", "לא"]
def paragraph34 : List String := ["ת\"ר", "אור", "ששבת", "מברכין", "עליו", "ושלא", "שבת", "אין", "מברכין", "עליו", "(מאי", "שבת)", "ומאי", "לא", "שבת"]
def context52bp20 : List String := ["מסייע", "ליה", "לר'", "יוחנן", "דא\"ר", "יוחנן", "פירורין", "שאין", "בהם", "כזית", "מותר", "לאבדן", "ביד"]
def context52bp24 : List String := ["רב", "הונא", "בר", "יהודה", "איקלע", "לבי", "רבא", "חזייה", "לרבא", "דבריך", "אבשמים", "ברישא", "א\"ל", "מכדי", "ב\"ש", "וב\"ה", "אמאור", "לא", "פליגי", "דתניא", "בש\"א", "נר", "ומזון", "בשמים", "והבדלה", "ובה\"א", "נר", "ובשמים", "מזון", "והבדלה"]
def context52bp25 : List String := ["עני", "רבא", "בתריה", "זו", "דברי", "ר\"מ", "אבל", "ר'", "יהודה", "אומר", "לא", "נחלקו", "ב\"ש", "וב\"ה", "על", "המזון", "שהוא", "בתחלה", "ועל", "הבדלה", "שהיא", "בסוף", "על", "מה", "נחלקו", "על", "המאור", "ועל", "הבשמים", "שבש\"א", "על", "המאור", "ואח\"כ", "בשמים", "ובה\"א", "בשמים", "ואח\"כ", "מאור"]
def context52bp29 : List String := ["מתיב", "רב", "יוסף", "(ישעיהו", "מה,", "ז)", "יוצר", "אור", "ובורא", "חשך", "(עמוס", "ד,", "יג)", "יוצר", "הרים", "ובורא", "רוח", "(ישעיהו", "מב,", "ה)", "בורא", "השמים", "ונוטיהם", "אלא", "א\"ר", "יוסף", "בברא", "ובורא", "כ\"ע", "לא", "פליגי", "דברא", "משמע", "כי", "פליגי", "במאור", "ומאורי", "דב\"ש", "סברי", "חדא", "נהורא", "איכא", "בנורא", "וב\"ה", "סברי", "טובא", "נהורי", "איכא", "בנורא", "תנ\"ה", "אמרו", "להם", "ב\"ה", "לב\"ש", "הרבה", "מאורות", "יש", "באור:"]
def context52bp31 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הכא", "במסבת", "עובדי", "כוכבים", "עסקינן", "מפני", "שסתם", "מסבת", "עובדי", "כוכבים", "לע\"ז", "היא"]
def context52bp33 : List String := ["א\"ר", "חנינא", "מסורא", "מה", "טעם", "קאמר", "מה", "טעם", "אין", "מברכין", "לא", "על", "הנר", "ולא", "על", "הבשמים", "של", "עכו\"ם", "מפני", "שסתם", "מסבת", "עובדי", "כוכבים", "לע\"ז"]
def context53ap2 : List String := ["אר\"נ", "בר", "יצחק", "מאי", "שבת", "ששבת", "מחמת", "מלאכת", "עבירה", "תנ\"ה", "עששית", "שהיתה", "דולקת", "והולכת", "כל", "היום", "כולו", "למ\"ש", "מברכין", "עליה:"]
def context52bp18 : List String := ["ת\"ר", "בש\"א", "מכבדין", "את", "הבית", "ואחר", "כך", "נוטלין", "לידים", "שאם", "אתה", "אומר", "נוטלין", "לידים", "תחלה", "נמצא", "אתה", "מפסיד", "את", "האוכלין", "אבל", "נט\"י", "לב\"ש", "תחלה", "לא", "סבירא", "להו", "מ\"ט", "משום", "פירורין"]
def context52bp19 : List String := ["ובה\"א", "אם", "שמש", "תלמיד", "חכם", "הוא", "נוטל", "פירורין", "שיש", "בהן", "כזית", "ומניח", "פירורין", "שאין", "בהן", "כזית"]
def context52bp26 : List String := ["וא\"ר", "יוחנן", "נהגו", "העם", "כב\"ה", "אליבא", "דרבי", "יהודה:"]
def context53ap1 : List String := ["אי", "נימא", "לא", "שבת", "מחמת", "מלאכה", "אפילו", "ממלאכה", "דהתירא", "והתניא", "אור", "של", "חיה", "ושל", "חולה", "מברכין", "עליו"]
def words : List String := paragraph17 ++ paragraph23 ++ paragraph27 ++ paragraph30 ++ paragraph34

inductive Rite where
  | food | lamp | spice | separation
  deriving DecidableEq
open Rite
def order (yehuda hillel : Bool) := if yehuda then
    if hillel then [food,spice,lamp,separation] else [food,lamp,spice,separation]
  else if hillel then [lamp,spice,food,separation] else [lamp,food,spice,separation]
def waste (large trained swept : Bool) := large && !trained && !swept
def disagreement (tense joseph : Bool) := tense != joseph
def blocked (unrest cult : Bool) := unrest || cult

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context52bp20.drop 3).take 1 = ["יוחנן"]) else
  if p = «rav-huna-bar-yehuda» then decide ((context52bp24.drop 0).take 4 = ["רב", "הונא", "בר", "יהודה"]) else
  if p = «rava» then decide ((context52bp25.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context52bp25.drop 8).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((context52bp25.drop 5).take 1 = ["ר\"מ"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context52bp29.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rav» then decide ((context52bp31.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context52bp31.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-hanina-from-sura» then decide ((context52bp33.drop 1).take 2 = ["חנינא", "מסורא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context53ap2.drop 0).take 3 = ["אר\"נ", "בר", "יצחק"]) else
  false

theorem crumbs (large trained : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context52bp18.drop 2).take 7 = ["מכבדין", "את", "הבית", "ואחר", "כך", "נוטלין", "לידים"] ∧
     (context52bp19.drop 6).take 5 = ["נוטל", "פירורין", "שיש", "בהן", "כזית"] ∧
     (words.drop 0).take 2 = ["בש\"א", "מכבדין"]) ∧
    ((waste large trained false ≠ waste large trained true ↔ large = true ∧ trained = false)) := by
  refine ⟨by decide, ?_⟩
  cases large <;> cases trained <;> decide

theorem spicesFirst (y h : Bool) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context52bp26.drop 2).take 3 = ["נהגו", "העם", "כב\"ה"] ∧
     (words.drop 3).take 3 = ["בש\"א", "נר", "ומזון"]) ∧
    ((order y h = [food, spice, lamp, separation] ↔ y = true ∧ h = true) ∧ (order y h).getLast? = some separation) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases h <;> decide

theorem wording (tense : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 2 = ["בש\"א", "שברא"]) ∧
    ((disagreement tense true = true ↔ tense = false) ∧ disagreement tense false ≠ disagreement tense true) := by
  refine ⟨by decide, ?_⟩
  cases tense <;> decide

theorem incense (flame cult : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 13).take 9 = ["בשלמא", "נר", "משום", "דלא", "שבת", "אלא", "בשמים", "מ\"ט", "לא"]) ∧
    ((blocked flame cult ≠ blocked false cult ↔ flame = true ∧ cult = false) ∧ blocked flame true = true) := by
  refine ⟨by decide, ?_⟩
  cases flame <;> cases cult <;> decide

theorem rest (ordinary forbidden : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (context53ap1.drop 10).take 7 = ["אור", "של", "חיה", "ושל", "חולה", "מברכין", "עליו"] ∧
     (words.drop 23).take 9 = ["אור", "ששבת", "מברכין", "עליו", "ושלא", "שבת", "אין", "מברכין", "עליו"]) ∧
    ((blocked (ordinary || forbidden) false ≠ blocked forbidden false ↔ ordinary = true ∧ forbidden = false)) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> cases forbidden <;> decide

end Talmud.FromSweepingToTheRestedLight
