import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27b:8–9, 27b:11–13, 27b:17–19. Bar Kappara had placed birds between fish and land animals. In the following contrast, gathering functions as an alternative to slaughter only where the two actions are juxtaposed. Quail supply the counterexample to the verb alone. After Rav Shmuel of Cappadocia’s comparison with fish, the teacher gives two answers, mud and water with a separate explanation for naming before Adam. The aligned edition names Rabban Yoḥanan ben Zakkai. The variants exchange which audience hears each. The challenges concern Rav Yehuda’s report from Rabbi Yitzḥak ben Pineḥas. Record whether each example must involve a bird. The first two can instead refer to a wild animal. The pinching example remains to answer separately. -/
namespace Talmud.GatheringBirdsAndFish
open Catalog

def paragraph8 : List String := ["דגים", "דלאו", "בני", "שחיטה", "נינהו", "מנלן", "אילימא", "משום", "דכתיב", "(במדבר", "יא,", "כב)", "הצאן", "ובקר", "ישחט", "להם", "אם", "את", "כל", "דגי", "הים", "יאסף", "להם", "באסיפה", "בעלמא", "סגי", "להו"]
def paragraph9 : List String := ["אלא", "מעתה", "גבי", "שליו", "דכתיב", "(במדבר", "יא,", "לב)", "ויאספו", "את", "השליו", "הכי", "נמי", "דלאו", "בשחיטה", "והא", "אמרת", "לפוטרו", "בולא", "כלום", "אי", "אפשר", "שכבר", "הוקש", "לבהמה", "התם", "לא", "כתיבא", "אסיפה", "במקום", "שחיטה", "דאחריני", "הכא", "כתיבא", "אסיפה", "במקום", "שחיטה", "דאחריני:"]
def paragraph11 : List String := ["ועוד", "שאלו", "כתוב", "אחד", "אומר", "(בראשית", "א,", "כ)", "ויאמר", "אלהים", "ישרצו", "המים", "שרץ", "נפש", "חיה", "ועוף", "יעופף", "אלמא", "ממיא", "איברו", "וכתיב", "(בראשית", "ב,", "יט)", "ויצר", "ה'", "אלהים", "מן", "האדמה", "כל", "חית", "השדה", "ואת", "כל", "עוף", "השמים", "אלמא", "מארעא", "איברו"]
def paragraph12 : List String := ["אמר", "לו", "מן", "הרקק", "נבראו", "ראה", "תלמידיו", "מסתכלים", "זה", "בזה", "אמר", "להם", "קשה", "בעיניכם", "שדחיתי", "את", "אויבי", "בקש", "מן", "המים", "נבראו", "ולמה", "הביאן", "אל", "האדם", "לקרות", "להן", "שם"]
def paragraph13 : List String := ["ויש", "אומרים", "בלשון", "אחר", "אמר", "לאותו", "הגמון", "ובלשון", "הראשון", "אמר", "להן", "לתלמידיו", "משום", "דכתיב", "על", "ויצר"]
def paragraph17 : List String := ["(סימן", "נתנבל", "דם", "במליקה)"]
def paragraph18 : List String := ["מיתיבי", "השוחט", "ונתנבלה", "בידו", "הנוחר", "והמעקר", "פטור", "מלכסות", "ואי", "אמרת", "אין", "שחיטה", "לעוף", "מן", "התורה", "נחירתו", "זו", "היא", "שחיטתו", "ליבעי", "כסוי", "מי", "סברת", "בעוף", "לא", "בחיה"]
def paragraph19 : List String := ["ת\"ש", "השוחט", "וצריך", "לדם", "חייב", "לכסות", "כיצד", "הוא", "עושה", "או", "נוחרו", "או", "עוקרו"]
def context27bp7 : List String := ["תני", "בר", "קפרא", "זאת", "תורת", "הבהמה", "והעוף", "הטיל", "הכתוב", "לעוף", "בין", "בהמה", "לדגים", "לחייבו", "בשני", "סימנין", "אי", "אפשר", "שכבר", "הוקש", "לדגים", "לפוטרו", "בלא", "כלום", "אי", "אפשר", "שכבר", "הוקש", "לבהמה", "הא", "כיצד", "הכשרו", "בסימן", "אחד"]
def context27bp10 : List String := ["דרש", "עובר", "גלילאה", "בהמה", "שנבראת", "מן", "היבשה", "הכשרה", "בשני", "סימנים", "דגים", "שנבראו", "מן", "המים", "הכשירן", "בולא", "כלום", "עוף", "שנברא", "מן", "הרקק", "הכשרו", "בסימן", "אחד", "אמר", "רב", "שמואל", "קפוטקאה", "תדע", "שהרי", "עופות", "יש", "להן", "קשקשת", "ברגליהם", "כדגים:"]
def context27bp14 : List String := ["אמר", "רב", "יהודה", "משום", "ר'", "יצחק", "בן", "פנחס", "אין", "שחיטה", "לעוף", "מן", "התורה", "שנאמר", "ושפך", "בשפיכה", "בעלמא", "סגי"]
def context28ap1 : List String := ["מאי", "לאו", "בעוף", "דקא", "בעי", "ליה", "לדמיה", "ליניכא", "לא", "בחיה", "דקא", "בעי", "ליה", "לדמיה", "ללכא:"]
def context28ap2 : List String := ["ת\"ש", "מלק", "בסכין", "מטמא", "בגדים", "אבית", "הבליעה", "ואי", "אמרת", "אין", "שחיטה", "לעוף", "מן", "התורה", "נהי", "נמי", "דכי", "תבר", "ליה", "שדרה", "ומפרקת", "הויא", "לה", "טרפה", "תהני", "לה", "סכין", "לטהרה", "מידי", "נבלה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph17 ++ paragraph18 ++ paragraph19

def contrast (gathering paired : Bool) := gathering && paired
def mud (alternate officer : Bool) := alternate != officer
def objections (firstBird secondBird : Bool) := [firstBird, secondBird, true]

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((context27bp7.drop 1).take 2 = ["בר", "קפרא"]) else
  if p = «adam» then decide ((words.drop 127).take 5 = ["אל", "האדם", "לקרות", "להן", "שם"]) else
  if p = «rav-shmuel-of-cappadocia» then decide ((context27bp10.drop 25).take 3 = ["רב", "שמואל", "קפוטקאה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context27bp14.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-yitzhak-ben-pinehas» then decide ((context27bp14.drop 5).take 3 = ["יצחק", "בן", "פנחס"]) else
  false

theorem quail (g paired : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 19).take 4 = ["דגי", "הים", "יאסף", "להם"] ∧
     (words.drop 52).take 7 = ["התם", "לא", "כתיבא", "אסיפה", "במקום", "שחיטה", "דאחריני"]) ∧
    (contrast true true = true ∧ contrast true false = false ∧ (contrast g paired ≠ g ↔ g = true ∧ paired = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases paired <;> decide

theorem audiences (v : Bool) :
    (inPassage «adam» = true ∧
     inPassage «rav-shmuel-of-cappadocia» = true ∧
     (words.drop 82).take 3 = ["אלמא", "ממיא", "איברו"] ∧
     (words.drop 106).take 3 = ["מן", "הרקק", "נבראו"] ∧
     (words.drop 139).take 5 = ["ובלשון", "הראשון", "אמר", "להן", "לתלמידיו"]) ∧
    (mud v true ≠ mud v false ∧ mud v true = mud (!v) false ∧ mud v false = mud (!v) true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem threeChallenges (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yitzhak-ben-pinehas» = true ∧
     (context28ap1.drop 8).take 2 = ["לא", "בחיה"] ∧
     (context28ap2.drop 1).take 2 = ["מלק", "בסכין"] ∧
     (words.drop 148).take 4 = ["(סימן", "נתנבל", "דם", "במליקה)"] ∧
     (words.drop 173).take 5 = ["מי", "סברת", "בעוף", "לא", "בחיה"] ∧
     (words.drop 179).take 5 = ["השוחט", "וצריך", "לדם", "חייב", "לכסות"]) ∧
    ((objections a b = [false,false,true] ↔ a = false ∧ b = false) ∧ (objections a b).getLast? = some true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GatheringBirdsAndFish
