import VerifiedTalmud.Catalog
/-! 18a:1–2, 18a:3, 18a:4–5, 18a:6–7, 18a:8–10, 18a:11, 18a:12–13, 18a:14. Within the forbidden distance, compare protecting only a present wall with anticipating one. Both explain the rule for a present wall. The reply points to the materials’ harmful character. For the stated three-handbreadth requirement use the wall as the measuring point. The reply identifies moisture as the reason for the rule. In both examples a three-handbreadth clearance at the wider part corresponds to four at the narrower. The damaging mechanisms, vibration and heat, differ. The reply limits the inference by distinguishing residential use. The permission for an established stable differs from the anticipatory restriction considered for other uses. Assume the intervening bedrock in the answer. The four-cubit working space and the permission beside a fence then need not decide a case of root penetration. In the branch without intervening rock, roots have crossed the boundary. The three handbreadths describe digging for the plow, not the planting setback. The twenty-five cubits describe root reach. Applying Rav Pappa’s purchaser case gives a possible history for the prior tree, without treating acquisition as the only possible history. The response again identifies harm without inferring permission to arrive first. Rabbi Yose’s following objection concerns reciprocal harm in the mustard example. -/
namespace Talmud.SpacingBeforeANeighborBuilds
open Catalog

set_option maxRecDepth 4096

def paragraph1 : List String := ["המלח", "ואת", "הסיד", "ואת", "הסלעים", "מכותלו", "של", "חבירו", "ג'", "טפחים", "או", "סד", "בסיד", "טעמא", "דאיכא", "כותל", "הא", "ליכא", "כותל", "סומך"]
def paragraph2 : List String := ["לא", "כי", "ליכא", "כותל", "נמי", "לא", "סמיך", "ואלא", "מאי", "קא", "משמע", "לן", "הא", "קא", "משמע", "לן", "דהני", "קשו", "לכותל"]
def paragraph3 : List String := ["תא", "שמע", "מרחיקים", "את", "הזרעים", "ואת", "המחרישה", "ואת", "מי", "רגלים", "מן", "הכותל", "שלשה", "טפחים", "טעמא", "דאיכא", "כותל", "הא", "ליכא", "כותל", "סמיך", "לא", "כי", "ליכא", "כותל", "נמי", "לא", "סמיך", "ואלא", "מאי", "קמ\"ל", "הא", "קא", "משמע", "לן", "דמתונתא", "קשה", "לכותל"]
def paragraph4 : List String := ["תא", "שמע", "ואת", "הריחים", "ג'", "מן", "השכב", "שהן", "ד'", "מן", "הרכב", "טעמא", "דאיכא", "כותל", "הא", "ליכא", "כותל", "סמיך", "לא", "כי", "ליכא", "כותל", "נמי", "לא", "סמיך", "ואלא", "מאי", "קא", "משמע", "לן", "הא", "קא", "משמע", "לן", "דטירייא", "קשה", "לכותל"]
def paragraph5 : List String := ["תא", "שמע", "ואת", "התנור", "שלשה", "מן", "הכליא", "שהן", "ד'", "מן", "השפה", "טעמא", "דאיכא", "כותל", "הא", "ליכא", "כותל", "סמיך", "לא", "כי", "ליכא", "כותל", "נמי", "לא", "סמיך", "אלא", "מאי", "קא", "משמע", "לן", "הא", "קא", "משמע", "לן", "דהבלא", "קשה", "לכותל"]
def paragraph6 : List String := ["תא", "שמע", "לא", "יפתח", "אדם", "חנות", "של", "נחתומין", "ושל", "צבעין", "תחת", "אוצרו", "של", "חבירו", "ולא", "רפת", "בקר", "טעמא", "דאיכא", "אוצר", "הא", "ליכא", "אוצר", "עביד"]
def paragraph7 : List String := ["דירה", "שאני", "דיקא", "נמי", "דתני", "עלה", "אם", "היתה", "רפת", "בקר", "קודמת", "לאוצר", "מותר"]
def paragraph8 : List String := ["תא", "שמע", "לא", "יטע", "אדם", "אילן", "סמוך", "לשדה", "אלא", "אם", "כן", "הרחיק", "ממנו", "ד'", "אמות", "ותני", "עלה", "ד'", "אמות", "שאמרו", "כדי", "עבודת", "הכרם"]
def paragraph9 : List String := ["טעמא", "דמשום", "כדי", "עבודת", "הכרם", "הא", "לאו", "משום", "כדי", "עבודת", "הכרם", "סמיך", "ואע\"ג", "דאיכא", "שרשין", "דקא", "מזקי", "הכא", "במאי", "עסקינן", "דמפסיק", "צונמא"]
def paragraph10 : List String := ["(דיקא", "נמי", "דקתני)", "היה", "גדר", "בינתים", "זה", "סומך", "לגדר", "מכאן", "וזה", "סומך", "לגדר", "מכאן"]
def paragraph11 : List String := ["אי", "הכי", "אימא", "סיפא", "היו", "שרשיו", "יוצאין", "בתוך", "של", "חבירו", "מעמיק", "להן", "שלשה", "טפחים", "כדי", "שלא", "יעכב", "המחרישה", "ואי", "דמפסיק", "צונמא", "מאי", "בעו", "התם", "הכי", "קאמר", "ואי", "לאו", "צונמא", "והיו", "שרשיו", "יוצאין", "לתוך", "של", "חבירו", "מעמיק", "שלשה", "טפחים", "כדי", "שלא", "יעכב", "המחרישה"]
def paragraph12 : List String := ["תא", "שמע", "מרחיקין", "את", "האילן", "מן", "הבור", "עשרים", "וחמש", "אמה", "טעמא", "דאיכא", "בור", "הא", "ליכא", "בור", "סמיך", "לא", "כי", "ליכא", "בור", "נמי", "לא", "סמיך", "והא", "קמ\"ל", "דעד", "כ\"ה", "אמה", "אזלי", "שרשים", "ומזקי", "לבור"]
def paragraph13 : List String := ["אי", "הכי", "אימא", "סיפא", "ואם", "אילן", "קדם", "לא", "יקוץ", "ואי", "דלא", "סמיך", "היכי", "משכחת", "לה", "כדא\"ר", "פפא", "בלוקח", "ה\"נ", "בלוקח"]
def paragraph14 : List String := ["תא", "שמע", "מרחיקין", "את", "המשרה", "מן", "הירק", "ואת", "הכרישין", "מן", "הבצלין", "ואת", "החרדל", "מן", "הדבורים", "טעמא", "דאיכא", "ירק", "הא", "ליכא", "ירק", "סמיך", "לא", "כי", "ליכא", "ירק", "נמי", "לא", "סמיך", "והא", "קמ\"ל", "דהני", "קשו", "אהדדי"]
def context18ap15 : List String := ["אי", "הכי", "אימא", "סיפא", "רבי", "יוסי", "מתיר", "בחרדל", "מפני", "שיכול", "לומר", "לו", "עד", "שאתה", "אומר", "לי", "הרחק", "חרדלך", "מן", "דבוראי", "הרחק", "דבורך", "מן", "חרדלאי", "שבאות", "ואוכלות", "לגלוגי", "חרדלאי"]
def context17bp16 : List String := ["תא", "שמע", "מרחיקין", "את", "הגפת", "ואת", "הזבל", "ואת"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

def barred (existing anticipatory : Bool) := existing || anticipatory
def dangerous (d : Nat) := decide (d < 3)
def innerGap (base : Nat) := base + 1
def prune (rock crossed : Bool) := !rock && crossed
def priorTree (bought planted : Bool) := bought && planted

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 337).take 2 = ["כדא\"ר", "פפא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context18ap15.drop 4).take 2 = ["רבי", "יוסי"]) else
  false

theorem inference (a : Bool) :
    ((context17bp16.drop 2).take 5 = ["מרחיקין", "את", "הגפת", "ואת", "הזבל"] ∧
     (words.drop 13).take 7 = ["טעמא", "דאיכא", "כותל", "הא", "ליכא", "כותל", "סומך"] ∧
     (words.drop 20).take 7 = ["לא", "כי", "ליכא", "כותל", "נמי", "לא", "סמיך"]) ∧
    (barred true a = true ∧ barred false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem damp (n : Nat) :
    ((words.drop 49).take 4 = ["מן", "הכותל", "שלשה", "טפחים"] ∧
     (words.drop 74).take 3 = ["דמתונתא", "קשה", "לכותל"]) ∧
    (dangerous 2 = true ∧ (dangerous n = false ↔ 3 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [dangerous] <;> omega

theorem measure (n : Nat) :
    ((words.drop 82).take 6 = ["מן", "השכב", "שהן", "ד'", "מן", "הרכב"] ∧
     (words.drop 119).take 6 = ["מן", "הכליא", "שהן", "ד'", "מן", "השפה"]) ∧
    (innerGap 3 = 4 ∧ (4 ≤ innerGap n ↔ 3 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold innerGap
  omega

theorem residential :
    ((words.drop 153).take 6 = ["לא", "יפתח", "אדם", "חנות", "של", "נחתומין"] ∧
     (words.drop 181).take 7 = ["אם", "היתה", "רפת", "בקר", "קודמת", "לאוצר", "מותר"]) ∧
    (barred false false ≠ barred false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem vineyard (crossed : Bool) :
    ((words.drop 208).take 3 = ["כדי", "עבודת", "הכרם"] ∧
     (words.drop 228).take 5 = ["הכא", "במאי", "עסקינן", "דמפסיק", "צונמא"] ∧
     (words.drop 236).take 3 = ["היה", "גדר", "בינתים"]) ∧
    (prune true crossed = false) := by
  refine ⟨by decide, ?_⟩
  cases crossed <;> decide

theorem roots (rock : Bool) :
    ((words.drop 273).take 9 = ["ואי", "לאו", "צונמא", "והיו", "שרשיו", "יוצאין", "לתוך", "של", "חבירו"] ∧
     (words.drop 282).take 7 = ["מעמיק", "שלשה", "טפחים", "כדי", "שלא", "יעכב", "המחרישה"]) ∧
    (prune rock true = true ↔ rock = false) := by
  refine ⟨by decide, ?_⟩
  cases rock <;> decide

theorem purchaser (present : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 291).take 8 = ["מרחיקין", "את", "האילן", "מן", "הבור", "עשרים", "וחמש", "אמה"] ∧
     (words.drop 322).take 9 = ["אי", "הכי", "אימא", "סיפא", "ואם", "אילן", "קדם", "לא", "יקוץ"] ∧
     (words.drop 340).take 2 = ["ה\"נ", "בלוקח"]) ∧
    (priorTree true present = present ∧ priorTree true true = true) := by
  refine ⟨by decide, ?_⟩
  cases present <;> decide

theorem crops (present : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 353).take 4 = ["ואת", "החרדל", "מן", "הדבורים"] ∧
     (words.drop 371).take 5 = ["והא", "קמ\"ל", "דהני", "קשו", "אהדדי"]) ∧
    (barred present true ≠ barred present false ↔ present = false) := by
  refine ⟨by decide, ?_⟩
  cases present <;> decide

end Talmud.SpacingBeforeANeighborBuilds
