import VerifiedTalmud.Catalog
/-! 48a:1–3, 48a:4–6, 48a:13–14, 48a:17–19, 48a:20–22, 48a:23. Encode the two preferences in turn. A derived location rule precedes an explicit one, and entering the innermost chamber breaks the tie among the sin offerings. Compare the three examples only. The northern location is stated for the flock. The conjunction links it with the earlier cattle passage. The question is whether the later provision may teach the earlier one. In the exchange following Rav Pappa’s analysis, grant the priority of juxtaposition on both sides. A rule limited to teaching the lower passage from the upper does not suffice for the reverse step. Rabbi Akiva’s shared law of guilt offerings supplies a common basis for the value. In the alternative argument the verbal link through valuation fails in one case, where the repeated expression about a ram can supply the link. After fixing slaughter and blood collection in the north, distinguish a priest reaching into that area from one actually standing there. The final requirement rules out the former. For this argument the northern location is already prescribed. Track the additional repeated verse invoked to establish indispensability without assuming repetition always has that effect. -/
namespace Talmud.TheNorthAndTheValuation
open Catalog

def paragraph1 : List String := ["פר", "ושעיר", "של", "יום", "הכיפורים", "כו':", "מכדי", "צפון", "בעולה", "כתיב", "ניתני", "עולה", "ברישא"]
def paragraph2 : List String := ["חטאת", "איידי", "דאתי", "מדרשא", "חביבא", "ליה"]
def paragraph3 : List String := ["וניתני", "חטאות", "החיצונות", "איידי", "דנכנס", "דמן", "לפני", "ולפנים", "חביבא", "ליה"]
def paragraph4 : List String := ["וצפונה", "בעולה", "היכא", "כתיבא", "(ויקרא", "א,", "יא)", "ושחט", "אותו", "על", "ירך", "המזבח", "צפונה"]
def paragraph5 : List String := ["אשכחן", "צאן", "בן", "בקר", "מנא", "לן", "אמר", "קרא", "ואם", "מן", "הצאן", "וי\"ו", "מוסיף", "על", "ענין", "ראשון", "וילמד", "עליון", "מתחתון"]
def paragraph6 : List String := ["הניחא", "למ\"ד", "מלמדין", "אלא", "למ\"ד", "אין", "מלמדין", "מאי", "איכא", "למימר"]
def paragraph13 : List String := ["ורבנן", "נמי", "הכתיב", "ואם", "נפש", "לימא", "בהא", "קמיפלגי", "דמר", "סבר", "היקש", "עדיף", "ומר", "סבר", "גזירה", "שוה", "עדיף"]
def paragraph14 : List String := ["לא", "דכ\"ע", "דהיקש", "עדיף", "ואמרי", "לך", "רבנן", "תחתון", "הוא", "דגמר", "מעליון"]
def paragraph17 : List String := ["תינח", "מאן", "דאית", "ליה", "תורת", "מאן", "דלית", "ליה", "תורת", "מהיכא", "גמר", "גמר", "(ויקרא", "ה,", "טו)", "בערכך", "בערכך"]
def paragraph18 : List String := ["תינח", "היכא", "דכתיב", "בערכך", "אשם", "שפחה", "חרופה", "דלא", "כתיב", "ביה", "בערכך", "מאי", "איכא", "למימר"]
def paragraph19 : List String := ["גמר", "באיל", "באיל:"]
def paragraph20 : List String := ["חטאת", "מנא", "לן", "דבעיא", "צפון", "דכתיב", "(ויקרא", "ד,", "כט)", "ושחט", "את", "החטאת", "במקום", "העולה"]
def paragraph21 : List String := ["אשכחן", "שחיטה", "קבלה", "מנא", "לן", "דכתיב", "(ויקרא", "ד,", "כה)", "ולקח", "הכהן", "מדם", "החטאת"]
def paragraph22 : List String := ["מקבל", "עצמו", "מנא", "לן", "אמר", "קרא", "ולקח", "לו", "יקח"]
def paragraph23 : List String := ["אשכחן", "למצוה", "לעכב", "מנין", "קרא", "אחרינא", "כתיב", "(ויקרא", "ד,", "כד)", "ושחט", "אותו", "במקום", "אשר", "ישחט", "את", "העולה", "ותניא", "היכן", "עולה", "נשחטה", "בצפון", "אף", "זה", "בצפון"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph13 ++ paragraph14 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23
def context48ap8 : List String := ["אמר", "רב", "פפא", "דכולי", "עלמא", "למידין", "והיינו", "טעמא", "דרבנן", "נאמר", "כאן", "מצות", "ונאמר", "בחטאת", "חלב", "מצות"]
def context48ap16 : List String := ["ורבי", "עקיבא", "הא", "סברא", "מנא", "ליה", "נפקא", "ליה", "(ויקרא", "ז,", "א)", "מזאת", "תורת", "האשם", "תורה", "אחת", "לכל", "האשמות"]
def context48ap15 : List String := ["לאשם", "בכסף", "שקלים", "שלא", "תאמר", "לא", "יהא", "ספיקו", "חמור", "מודאו", "מה", "ודאו", "חטאת", "בת", "דנקא", "אף", "ספיקו", "אשם", "בר", "דנקא"]
def priority (derived inner : Bool) := 2 * derived.toNat + inner.toNat
def appliesAbove (connected upward : Bool) := connected && upward
def valuation (common valuationLink ramLink : Bool) := common || valuationLink || ramLink
def north (slaughter collection priest : Bool) := slaughter && collection && priest
def indispensable (prescribed repeatedText : Bool) := prescribed && repeatedText
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context48ap8.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-akiva» then decide ((context48ap16.drop 0).take 2 = ["ורבי", "עקיבא"]) else
  false

theorem ordering  :
    ((words.drop 0).take 5 = ["פר", "ושעיר", "של", "יום", "הכיפורים"] ∧
     (words.drop 14).take 5 = ["איידי", "דאתי", "מדרשא", "חביבא", "ליה"] ∧
     (words.drop 22).take 7 = ["איידי", "דנכנס", "דמן", "לפני", "ולפנים", "חביבא", "ליה"]) ∧
    (priority true true > priority true false ∧ priority true false > priority false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem transfer (up : Bool) :
    ((words.drop 36).take 6 = ["ושחט", "אותו", "על", "ירך", "המזבח", "צפונה"] ∧
     (words.drop 53).take 5 = ["וי\"ו", "מוסיף", "על", "ענין", "ראשון"] ∧
     (words.drop 64).take 4 = ["אלא", "למ\"ד", "אין", "מלמדין"]) ∧
    (appliesAbove true up = true ↔ up = true) := by
  refine ⟨by decide, ?_⟩
  cases up <;> decide

theorem direction  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 79).take 9 = ["דמר", "סבר", "היקש", "עדיף", "ומר", "סבר", "גזירה", "שוה", "עדיף"] ∧
     (words.drop 88).take 4 = ["לא", "דכ\"ע", "דהיקש", "עדיף"] ∧
     (words.drop 95).take 4 = ["תחתון", "הוא", "דגמר", "מעליון"]) ∧
    (appliesAbove true false = false ∧ appliesAbove true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem valuationLinks (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 104).take 4 = ["מאן", "דלית", "ליה", "תורת"] ∧
     (words.drop 114).take 2 = ["בערכך", "בערכך"] ∧
     (words.drop 120).take 7 = ["אשם", "שפחה", "חרופה", "דלא", "כתיב", "ביה", "בערכך"] ∧
     (words.drop 130).take 3 = ["גמר", "באיל", "באיל:"]) ∧
    (((context48ap15.drop 0).take 3 = ["לאשם", "בכסף", "שקלים"]) ∧ (valuation false false r = r ∧ valuation true false r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem northPositions (p : Bool) :
    ((words.drop 142).take 5 = ["ושחט", "את", "החטאת", "במקום", "העולה"] ∧
     (words.drop 156).take 4 = ["ולקח", "הכהן", "מדם", "החטאת"] ∧
     (words.drop 160).take 4 = ["מקבל", "עצמו", "מנא", "לן"] ∧
     (words.drop 166).take 3 = ["ולקח", "לו", "יקח"]) ∧
    (north true true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem repetition (repeated : Bool) :
    ((words.drop 169).take 4 = ["אשכחן", "למצוה", "לעכב", "מנין"] ∧
     (words.drop 173).take 3 = ["קרא", "אחרינא", "כתיב"] ∧
     (words.drop 187).take 7 = ["היכן", "עולה", "נשחטה", "בצפון", "אף", "זה", "בצפון"]) ∧
    (indispensable true repeated = repeated ∧ indispensable false repeated = false) := by
  refine ⟨by decide, ?_⟩
  cases repeated <;> decide

end Talmud.TheNorthAndTheValuation
