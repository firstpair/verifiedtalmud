import VerifiedTalmud.Catalog
/-! 105b:1, 105b:2, 105b:4, 105b:5, 105b:6. For Ravina’s one cup distinguish the availability of a later remedy from Rav Naḥman bar Yitzḥak’s preference for welcoming the day immediately. Assume postponement would otherwise serve both uses. Holding the value of prompt entry fixed, only departure allows planned delay in this comparison. The answer gives a separate reason to prolong the day. Compare separate obligations with a rule under which the prayer fulfills the cup requirement. Only prior prayer can distinguish them. Assume each separate blessing needs the same positive minimum. Show that a feasible split exists exactly when there are two full measures, allowing extra volume on either side. Distinguish a cup impaired by prior tasting from a person still able to recite havdala after eating. Compare tasting between the blessings with reserving the cup for both, in the order attributed to Beit Shammai by Rabbi Yehuda. -/
namespace Talmud.OneCupAtTheTwoBoundaries
open Catalog

def paragraph1 : List String := ["קידוש", "היום", "מפני", "שקידוש", "היום", "קודם", "לכבוד", "יום", "(וכבוד", "לילה)", "ואם", "איתא", "לישבקיה", "עד", "למחר", "וליעביד", "ביה", "תרתי", "א\"ל", "חביבה", "מצוה", "בשעתה"]
def paragraph2 : List String := ["ומי", "אמרינן", "חביבה", "מצוה", "בשעתה", "והא", "תניא", "הנכנס", "לביתו", "במוצאי", "שבת", "מברך", "על", "היין", "ועל", "המאור", "ועל", "הבשמים", "ואחר", "כך", "אומר", "הבדלה", "על", "הכוס", "ואם", "אין", "לו", "אלא", "כוס", "אחד", "מניחו", "עד", "לאחר", "המזון", "ומשלשלן", "כולן", "לאחריו", "ולא", "אמרינן", "חביבה", "מצוה", "בשעתה"]
def paragraph4 : List String := ["שמע", "מינה", "מיהא", "מתני'", "תמני", "ש\"מ", "המבדיל", "בתפלה", "צריך", "שיבדיל", "על", "הכוס"]
def paragraph5 : List String := ["וש\"מ", "ברכה", "טעונה", "כוס", "וש\"מ", "כוס", "של", "ברכה", "צריך", "שיעור"]
def paragraph6 : List String := ["וש\"מ", "המברך", "צריך", "שיטעו'", "וש\"מ", "טעמו", "פגמו", "וש\"מ", "טעם", "מבדיל"]
def context105ap8 : List String := ["בעא", "מיניה", "רבינא", "מרב", "נחמן", "בר", "יצחק", "מי", "שלא", "קידש", "בערב", "שבת", "מהו", "שיקדש", "והולך", "כל", "היום", "כולו", "א\"ל", "מדאמרי", "בני", "רבי", "חייא", "מי", "שלא", "הבדיל", "במוצאי", "שבת", "מבדיל", "והולך", "כל", "השבת", "כולו", "הכא", "נמי", "מי", "שלא", "קידש", "בערב", "שבת", "מקדש", "והולך", "כל", "היום", "כולו"]
def context105ap9 : List String := ["איתיביה", "לילי", "שבת", "ולילי", "יום", "טוב", "יש", "בהן", "קדושה", "על", "הכוס", "ויש", "בהן", "הזכרה", "בברכת", "המזון", "שבת", "ויום", "טוב", "אין", "בהם", "קדושה", "על", "הכוס", "ויש", "בהן", "הזכרה", "בברכת", "המזון"]
def context105ap10 : List String := ["ואי", "סלקא", "דעתך", "מי", "שלא", "קידש", "בערב", "שבת", "מקדש", "והולך", "כל", "היום", "כולו", "שבת", "ויום", "טוב", "נמי", "משכחת", "להו", "דיש", "בהן", "קדושה", "על", "הכוס", "דאי", "לא", "קידש", "מאורתא", "מקדש", "למחר", "אמר", "ליה", "דאי", "לא", "קתני"]
def context105ap11 : List String := ["איתיביה", "כבוד", "יום", "וכבוד", "לילה", "כבוד", "יום", "קודם", "ואם", "אין", "לו", "אלא", "כוס", "אחד", "אומר", "עליו"]
def context105bp3 : List String := ["א\"ל", "אנא", "לא", "חכימא'", "אנא", "ולא", "חוזאה", "אנא", "ולא", "יחידא'", "אנא", "אלא", "גמרנא", "וסדרנא", "אנא", "וכן", "מורין", "בבי", "מדרשא", "כוותי", "שאני", "לן", "בין", "עיולי", "יומא", "לאפוקי", "יומא", "עיולי", "יומא", "כל", "כמה", "דמקדמינן", "ליה", "עדיף", "ומחבבינן", "ליה", "אפוקי", "יומא", "מאחרינן", "ליה", "כי", "היכי", "דלא", "ליהוי", "עלן", "כטונא"]
def context106ap1 : List String := ["ושמע", "מינה", "אומר", "ב'", "קדושות", "על", "כוס", "אחד", "וש\"מ", "ב\"ש", "היא", "ואליבא", "דרבי", "יהודה"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph4 ++ paragraph5 ++ paragraph6

def postpone (entry preferNow : Bool) := !entry || !preferNow
def cupDue (prayed discharged : Bool) := !(prayed && discharged)
def canSplit (volume required : Nat) := decide (2*required ≤ volume)
def reuse (tasted impaired : Bool) := !(tasted && impaired)

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context105ap8.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context105ap8.drop 3).take 4 = ["מרב", "נחמן", "בר", "יצחק"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context106ap1.drop 11).take 3 = ["ואליבא", "דרבי", "יהודה"]) else
  if p = «shammai» then decide ((context106ap1.drop 9).take 1 = ["ב\"ש"]) else
  false

theorem entering (p : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (context105ap11.drop 8).take 8 = ["ואם", "אין", "לו", "אלא", "כוס", "אחד", "אומר", "עליו"] ∧
     (context105bp3.drop 27).take 7 = ["עיולי", "יומא", "כל", "כמה", "דמקדמינן", "ליה", "עדיף"] ∧
     (context105ap9.drop 16).take 8 = ["שבת", "ויום", "טוב", "אין", "בהם", "קדושה", "על", "הכוס"] ∧
     (context105ap10.drop 24).take 6 = ["דאי", "לא", "קידש", "מאורתא", "מקדש", "למחר"] ∧
     (words.drop 12).take 6 = ["לישבקיה", "עד", "למחר", "וליעביד", "ביה", "תרתי"] ∧
     (words.drop 19).take 3 = ["חביבה", "מצוה", "בשעתה"]) ∧
    (postpone true p ≠ postpone true false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem leaving (e : Bool) :
    ((context105bp3.drop 36).take 4 = ["אפוקי", "יומא", "מאחרינן", "ליה"] ∧
     (words.drop 46).take 10 = ["ואם", "אין", "לו", "אלא", "כוס", "אחד", "מניחו", "עד", "לאחר", "המזון"]) ∧
    (postpone e true = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem prayer (p : Bool) :
    ((words.drop 70).take 6 = ["המבדיל", "בתפלה", "צריך", "שיבדיל", "על", "הכוס"]) ∧
    (cupDue p false ≠ cupDue p true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem measure (v m : Nat) :
    ((words.drop 77).take 9 = ["ברכה", "טעונה", "כוס", "וש\"מ", "כוס", "של", "ברכה", "צריך", "שיעור"]) ∧
    (canSplit v m = true ↔ ∃ x y : Nat, x+y = v ∧ m ≤ x ∧ m ≤ y) := by
  refine ⟨by decide, ?_⟩
  simp only [canSplit, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨m,v-m,by omega,by omega,by omega⟩
  · rintro ⟨x,y,h,a,b⟩
    omega

theorem sharing (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shammai» = true ∧
     (context106ap1.drop 4).take 4 = ["קדושות", "על", "כוס", "אחד"] ∧
     (words.drop 87).take 3 = ["המברך", "צריך", "שיטעו'"] ∧
     (words.drop 91).take 2 = ["טעמו", "פגמו"] ∧
     (words.drop 94).take 2 = ["טעם", "מבדיל"]) ∧
    (reuse false i ≠ reuse true i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OneCupAtTheTwoBoundaries
