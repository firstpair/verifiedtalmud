import VerifiedTalmud.Catalog
/-! 4a:1–2, 4a:6–7, 4a:8, 4a:9, 4a:10. In Rav Ashi’s exchange with Rava, read Ulla’s early prohibition as a cause of piggul. Hold all other requirements fixed. Presence of the cause and completion of the status can differ until the final rite. Following Ravina’s citation of Ilfa and the answer about clarification at sprinkling, represent susceptibility to disqualification separately from completed piggul. The loaves’ earlier status alone cannot settle the later question of misuse. For meat ordinarily released by sprinkling, compare the position attributed to Rav Giddel with its contrary. Only a report extending past sprinkling can separate them. Before the rite, persistence holds for either type of offering independently of any impediment to release. This explains why the restricted teaching seems obvious. Even after sprinkling, a wholly altar-bound offering cannot decide whether the defect prevents release. That limitation is exactly what removes the distinction between the two predictions. -/
namespace Talmud.WhenProhibitedIntentTakesEffect
open Catalog

def paragraph1 : List String := ["והא", "קתני", "אם", "אחרים", "מביא", "לידי", "פיגול", "הוא", "עצמו", "לא", "כ\"ש"]
def paragraph2 : List String := ["הא", "נמי", "איסורא", "דמייתי", "לידי", "פיגול"]
def paragraph6 : List String := ["אי", "הכי", "גבי", "תודה", "נמי", "עד", "דזריק"]
def paragraph7 : List String := ["מאי", "קדש", "ליפסל", "דבעי", "שריפה"]
def paragraph8 : List String := ["לימא", "מסייע", "ליה", "הפיגול", "לעולם", "מועלין", "בו", "לאו", "אע\"ג", "דאיזריק", "דם", "ומסייע", "ליה"]
def paragraph9 : List String := ["לא", "דלא", "זרק", "הדם", "אי", "דלא", "זרק", "הדם", "מאי", "למימרא"]
def paragraph10 : List String := ["אלא", "לעולם", "דזריק", "וכי", "תניא", "ההיא", "בעולה", "אי", "בעולה", "פשיטא", "דגבוה", "היא", "כולה"]
def context3bp13 : List String := ["אמר", "ליה", "רב", "אשי", "לרבא", "והא", "אמר", "עולא", "קומץ", "פיגול", "שהעלו", "לגבי", "מזבח", "פקע", "פיגולו", "ממנו"]
def context3bp14 : List String := ["וקמיצה", "היינו", "שחיטה"]
def context3bp15 : List String := ["אמר", "ליה", "איסורא", "דמייתי", "לידי", "פיגול"]
def context4ap3 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "והאמר", "אילפא", "מחלוקת", "בשתי", "עבודות"]
def context4ap5 : List String := ["ה\"נ", "לכי", "זריק", "תיגלי", "מילתא", "אי", "בעבודה", "אחת", "אי", "בשתי", "עבודות"]
def context3bp10 : List String := ["שחטה", "עד", "שלא", "קרמו", "פניה", "בתנור", "ואפילו", "קרמו", "כולן", "חוץ", "מאחת", "מהן", "לא", "קדש", "הלחם", "שחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם"]
def context3bp8 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "זריקת", "פיגול", "אינו", "מוציא", "מידי", "מעילה", "בקדשי", "קדשים", "ואינו", "מביא", "לידי", "מעילה", "בקדשים", "קלים"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10

def finalized (intent rite : Bool) := intent && rite
def loaves (attached disqualified rite : Bool) :=
  (attached && disqualified, finalized disqualified rite)
def persists (whollyAltar sprinkled blocksRelease : Bool) :=
  whollyAltar || !sprinkled || blocksRelease

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context3bp13.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «rava» then decide ((context3bp13.drop 4).take 1 = ["לרבא"]) else
  if p = «ulla» then decide ((context3bp13.drop 6).take 2 = ["אמר", "עולא"]) else
  if p = «ravina-(i)» then decide ((context4ap3.drop 2).take 3 = ["רבינא", "לרב", "אשי"]) else
  if p = «ilfa» then decide ((context4ap3.drop 5).take 2 = ["והאמר", "אילפא"]) else
  false

theorem earlyStage (i r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «ulla» = true ∧
     (context3bp14.drop 0).take 3 = ["וקמיצה", "היינו", "שחיטה"] ∧
     (context3bp15.drop 2).take 4 = ["איסורא", "דמייתי", "לידי", "פיגול"] ∧
     (words.drop 2).take 9 = ["אם", "אחרים", "מביא", "לידי", "פיגול", "הוא", "עצמו", "לא", "כ\"ש"] ∧
     (words.drop 11).take 6 = ["הא", "נמי", "איסורא", "דמייתי", "לידי", "פיגול"]) ∧
    (i ≠ finalized i r ↔ i = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases r <;> decide

theorem breadStatus (a d r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «ilfa» = true ∧
     (context4ap5.drop 1).take 4 = ["לכי", "זריק", "תיגלי", "מילתא"] ∧
     (context3bp10.drop 16).take 6 = ["חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם"] ∧
     (words.drop 17).take 7 = ["אי", "הכי", "גבי", "תודה", "נמי", "עד", "דזריק"] ∧
     (words.drop 24).take 5 = ["מאי", "קדש", "ליפסל", "דבעי", "שריפה"]) ∧
    ((loaves a d r).1 = true ∧ (loaves a d r).2 = false ↔ a = true ∧ d = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> cases r <;> decide

theorem proposedTest (s : Bool) :
    ((context3bp8.drop 0).take 7 = ["אמר", "רב", "גידל", "אמר", "רב", "זריקת", "פיגול"] ∧
     (words.drop 32).take 8 = ["הפיגול", "לעולם", "מועלין", "בו", "לאו", "אע\"ג", "דאיזריק", "דם"]) ∧
    (persists false s true ≠ persists false s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem withoutSprinkling (a b : Bool) :
    ((context3bp8.drop 0).take 7 = ["אמר", "רב", "גידל", "אמר", "רב", "זריקת", "פיגול"] ∧
     (words.drop 42).take 10 = ["לא", "דלא", "זרק", "הדם", "אי", "דלא", "זרק", "הדם", "מאי", "למימרא"]) ∧
    (persists a false b = true ∧ persists a false b = persists a false (!b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem burntOffering (a : Bool) :
    ((context3bp8.drop 0).take 7 = ["אמר", "רב", "גידל", "אמר", "רב", "זריקת", "פיגול"] ∧
     (words.drop 52).take 7 = ["אלא", "לעולם", "דזריק", "וכי", "תניא", "ההיא", "בעולה"] ∧
     (words.drop 61).take 4 = ["פשיטא", "דגבוה", "היא", "כולה"]) ∧
    (persists a true true = persists a true false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhenProhibitedIntentTakesEffect
