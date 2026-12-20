import VerifiedTalmud.Catalog
/-! 13b:6, 13b:7, 13b:10–11, 13b:12, 13b:13–14. Contrast eating the remainder with burning the frankincense. On the explanation of Rabbi Yosei, freedom to burn in either order removes the prerequisite, even when both are fixed together. Two lambs illustrate the separate case. In this comparison the Rabbis count a shared vessel as unifying the two components even when neither must precede the other. Rav Mari asks about placing the handful in a vessel. A resemblance test based on physical motion distinguishes active placement from automatic flow, even if both are required. Rabbi Yannai invalidates gathering by an outsider. Rabbi Yirmeya classes it as conveyance. If necessity alone supplies a counterpart, an indispensable action qualifies even without physical resemblance. Match the two acts by vessel sanctification. This explains agreement in the placement case while still allowing disagreement on another indispensable action lacking the same shared effect. -/
namespace Talmud.OneVesselAndTwoPermittingActs
open Catalog

def paragraph6 : List String := ["מאי", "אינה", "מן", "המנחה", "אינה", "בעיכוב", "מנחה", "דלאו", "כי", "היכי", "דמעכב", "להו", "קומץ", "לשירים", "דכמה", "דלאו", "מתקטר", "קומץ", "לא", "מיתאכלי", "שירים", "ה\"נ", "מעכב", "לה", "ללבונה", "אלא", "אי", "בעי", "האי", "מקטר", "ברישא", "ואי", "בעי", "האי", "מקטר", "ברישא"]
def paragraph7 : List String := ["ורבנן", "כי", "אמרינן", "אין", "מתיר", "מפגל", "את", "המתיר", "(גבי", "שחט", "אחד", "מן", "הכבשים", "לאכול", "מחבירו", "למחר", "דאמרת", "שניהם", "כשרים)", "ה\"מ", "היכא", "דלא", "איקבעו", "בחד", "מנא", "אבל", "היכא", "דאיקבעו", "בחד", "מנא", "כחד", "דמי"]
def paragraph10 : List String := ["בשלמא", "קומץ", "היינו", "שוחט", "מוליך", "נמי", "היינו", "מוליך", "מקטיר", "היינו", "זורק", "אלא", "נותן", "בכלי", "מאי", "קא", "עביד"]
def paragraph11 : List String := ["אילימא", "משום", "דדמי", "לקבלה", "מי", "דמי", "התם", "ממילא", "הכא", "קא", "שקיל", "ורמי"]
def paragraph12 : List String := ["אלא", "משום", "דכיון", "דלא", "סגיא", "ליה", "דלא", "עבד", "לה", "עבודה", "חשובה", "היא", "על", "כרחיך", "משוי", "לה", "כקבלה", "ה\"נ", "כיון", "דלא", "סגיא", "לה", "דלא", "עבד", "לה", "עבודה", "חשובה", "היא", "על", "כרחיך", "משוי", "לה", "כי", "הולכה"]
def paragraph13 : List String := ["לא", "לעולם", "דדמי", "לקבלה", "ודקא", "קשיא", "לך", "התם", "ממילא", "הכא", "קא", "שקיל", "ורמי"]
def paragraph14 : List String := ["מכדי", "תרוייהו", "קדושת", "כלי", "הוא", "מה", "לי", "ממילא", "מה", "לי", "קא", "שקיל", "ורמי:"]
def context13bp5 : List String := ["ומי", "מצית", "אמרת", "טעמא", "דר'", "יוסי", "בלבונה", "לאו", "משום", "דלאו", "מינה", "דמנחה", "היא", "והא", "קתני", "סיפא", "אמרו", "לו", "מה", "שינתה", "מן", "הזבח", "אמר", "להן", "הזבח", "דמו", "ובשרו", "ואימוריו", "אחד", "ולבונה", "אינה", "מן", "המנחה"]
def context13bp8 : List String := ["א\"ר", "ינאי", "ליקוט", "לבונה", "בזר", "פסול", "מ\"ט", "א\"ר", "ירמיה", "משום", "הולכה", "נגעו", "בה", "קסבר", "הולכה", "שלא", "ברגל", "שמה", "הולכה", "והולכה", "בזר", "פסולה"]
def context13bp9 : List String := ["אמר", "רב", "מרי", "אף", "אנן", "נמי", "תנינא", "זה", "הכלל", "כל", "הקומץ", "ונותן", "בכלי", "והמוליך", "והמקטיר"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

def affects (priorRequired fixedTogether useVesselTest : Bool) :=
  priorRequired || (useVesselTest && fixedTogether)
def candidate (needed similar : Bool) (necessity : Bool) :=
  if necessity then needed else similar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context13bp5.drop 5).take 2 = ["יוסי", "בלבונה"]) else
  if p = «rabbi-yannai» then decide ((context13bp8.drop 1).take 5 = ["ינאי", "ליקוט", "לבונה", "בזר", "פסול"]) else
  if p = «rabbi-yirmeyah» then decide ((context13bp8.drop 8).take 3 = ["ירמיה", "משום", "הולכה"]) else
  if p = «rav-mari-b-rachel» then decide ((context13bp9.drop 0).take 3 = ["אמר", "רב", "מרי"]) else
  false

theorem eitherOrder (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 7 = ["דכמה", "דלאו", "מתקטר", "קומץ", "לא", "מיתאכלי", "שירים"] ∧
     (words.drop 26).take 10 = ["אי", "בעי", "האי", "מקטר", "ברישא", "ואי", "בעי", "האי", "מקטר", "ברישא"]) ∧
    (affects true v false = true ∧ affects false v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem unity (p v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 39).take 5 = ["אין", "מתיר", "מפגל", "את", "המתיר"] ∧
     (words.drop 62).take 6 = ["היכא", "דאיקבעו", "בחד", "מנא", "כחד", "דמי"]) ∧
    (affects p v true ≠ affects p v false ↔ p = false ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

theorem motion (n : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 79).take 6 = ["אלא", "נותן", "בכלי", "מאי", "קא", "עביד"] ∧
     (words.drop 91).take 6 = ["התם", "ממילא", "הכא", "קא", "שקיל", "ורמי"]) ∧
    (candidate n true false ≠ candidate n false false ∧ candidate n true true = candidate n false true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem necessity (s : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 115).take 10 = ["כיון", "דלא", "סגיא", "לה", "דלא", "עבד", "לה", "עבודה", "חשובה", "היא"] ∧
     (words.drop 127).take 4 = ["משוי", "לה", "כי", "הולכה"]) ∧
    (candidate true s true ≠ candidate true s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem vessel (v : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 131).take 4 = ["לא", "לעולם", "דדמי", "לקבלה"] ∧
     (words.drop 145).take 4 = ["תרוייהו", "קדושת", "כלי", "הוא"]) ∧
    (candidate true v true = candidate true v false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.OneVesselAndTwoPermittingActs
