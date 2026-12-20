import VerifiedTalmud.Catalog
/-! 28b:7, 28b:8–9, 28b:12–13, 28b:14, 28b:15. In the question following Rabbi Yoḥanan’s report, let true mark the verse for wrong time. Reversal swaps the two readings while preserving the number of verses assigned to time. Encode the two proposed uses of the same similarity, supporting the analogy or the nearby exclusion. Opposite directions yield distinct assignments despite agreement about resemblance. In Rava’s exposition hold other disqualifications absent. Distinguish the qualifying thought from the completed state that carries piggul consequences. Attach the defect to the offering during its service. Given a strictly earlier act, the interval before the third day already falls after that act. This is distinct from the completion requirement. Exclude a mixture with another disqualifying thought. For wrong time and otherwise complete service, this qualification alone changes the classification. -/
namespace Talmud.WhenAnOfferingBecomesPiggul
open Catalog

def paragraph7 : List String := ["ומאי", "חזית", "דקרא", "אריכא", "בחוץ", "לזמנו", "ושלישי", "דפרשת", "קדושים", "תהיו", "חוץ", "למקומו", "איפוך", "אנא"]
def paragraph8 : List String := ["מסתברא", "אריכא", "בחוץ", "לזמנו", "דגמר", "עון", "עון", "מנותר", "דדמי", "ליה", "בז\"ב"]
def paragraph9 : List String := ["אדרבה", "אריכא", "בחוץ", "למקומו", "ושלישי", "דקדושים", "תהיו", "בחוץ", "לזמנו", "משום", "דדמי", "ליה", "סמכיה", "וקא", "ממעט", "ליה"]
def paragraph12 : List String := ["שלישי", "זה", "חוץ", "לזמנו"]
def paragraph13 : List String := ["לא", "ירצה", "כהרצאת", "כשר", "כן", "הרצאת", "פסול", "ומה", "הרצאת", "כשר", "עד", "שיקריבו", "כל", "מתיריו", "אף", "הרצאת", "פסול", "עד", "שיקרבו", "כל", "מתיריו"]
def paragraph14 : List String := ["המקריב", "בהקרבה", "הוא", "נפסל", "ואינו", "נפסל", "בשלישי", "אותו", "בזבח", "הכתוב", "מדבר", "ואינו", "מדבר", "בכהן"]
def paragraph15 : List String := ["לא", "יחשב"]
def context28bp10 : List String := ["אלא", "אמר", "רבא", "כולהו", "מקרא", "אריכא", "אתיין", "דכתיב", "(ויקרא", "ז,", "יח)", "האכל", "יאכל", "בשתי", "אכילות", "הכתוב", "מדבר", "אחד", "אכילת", "אדם", "ואחד", "אכילת", "מזבח"]
def context28bp5 : List String := ["אלא", "אמר", "רבי", "יוחנן", "תני", "זבדי", "בר", "לוי", "אתיא", "קודש", "קודש", "כתיב", "הכא", "(ויקרא", "יט,", "ח)", "את", "קדש", "ה'", "חילל", "ונכרתה", "וכתיב", "התם", "(שמות", "כט,", "לד)", "ושרפת", "את", "הנותר", "באש", "וגו'", "מה", "להלן", "נותר", "אף", "כאן", "נותר"]
def context28bp6 : List String := ["ומיעט", "רחמנא", "גבי", "נותר", "ואוכליו", "עונו", "ישא", "למעוטי", "חוץ", "למקומו", "מכרת"]
def context29ap1 : List String := ["לא", "יערב", "בו", "מחשבות", "אחרות"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def piggul (wrongTime allActs mixed : Bool) := wrongTime && allActs && !mixed
def reading (timeOnLong : Bool) := (timeOnLong, !timeOnLong)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context28bp10.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context28bp5.drop 2).take 2 = ["רבי", "יוחנן"]) else
  false

theorem exchangeOfVerses (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context28bp6.drop 7).take 4 = ["למעוטי", "חוץ", "למקומו", "מכרת"] ∧
     (words.drop 12).take 2 = ["איפוך", "אנא"]) ∧
    (reading (!l) = (reading l).swap ∧ reading l ≠ reading (!l)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem opposingUsesOfSimilarity (analogy exclusion : Bool) :
    ((words.drop 18).take 4 = ["דגמר", "עון", "עון", "מנותר"] ∧
     (words.drop 34).take 7 = ["משום", "דדמי", "ליה", "סמכיה", "וקא", "ממעט", "ליה"]) ∧
    (reading analogy = reading (!exclusion) ↔ analogy ≠ exclusion) := by
  refine ⟨by decide, ?_⟩
  cases analogy <;> cases exclusion <;> decide

theorem completion (t a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 41).take 4 = ["שלישי", "זה", "חוץ", "לזמנו"] ∧
     (words.drop 62).take 4 = ["עד", "שיקרבו", "כל", "מתיריו"]) ∧
    (piggul t a false ≠ t ↔ t = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

theorem timeOfDisqualification (act third now : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 67).take 6 = ["בהקרבה", "הוא", "נפסל", "ואינו", "נפסל", "בשלישי"] ∧
     (words.drop 74).take 3 = ["בזבח", "הכתוב", "מדבר"]) ∧
    (act < third → (act ≤ now ∧ ¬third ≤ now ↔ act ≤ now ∧ now < third)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem mixedThoughts (t a m : Bool) :
    (inPassage «rava» = true ∧
     (context29ap1.drop 0).take 5 = ["לא", "יערב", "בו", "מחשבות", "אחרות"] ∧
     (words.drop 80).take 2 = ["לא", "יחשב"]) ∧
    (piggul t a false ≠ piggul t a m ↔ t = true ∧ a = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> cases m <;> decide

end Talmud.WhenAnOfferingBecomesPiggul
