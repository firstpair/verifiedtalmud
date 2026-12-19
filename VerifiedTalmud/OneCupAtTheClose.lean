import VerifiedTalmud.Catalog
/-! 52a:7, 52a:8–9, 52a:10–11, 52a:13–15, 52a:19. For Beit Shammai under the reading attributed to Rabbi Yehuda, favor an early welcome but a delayed departure to avoid the appearance of a burden. In the proposed reconstruction transfer a taste to the hand, avoiding direct drinking. Rabbi Ḥiyya’s wording subsequently prompts attribution to two different teachers. Let a sip be positive but smaller than the required measure. An excess of exactly the sip leaves one full measure and was initially below two. For ordinary food the suggested route from second-degree hands to the cup requires intervening liquid. Washing first precludes the starting condition. Use exterior and interior in that order. Exterior contamination by liquid leaves the inside unaffected, while the continuation makes interior contamination affect the whole vessel. -/
namespace Talmud.OneCupAtTheClose
open Catalog

def paragraph7 : List String := ["ומכל", "מקום", "קשיא", "קא", "סברי", "בית", "שמאי", "שאני", "עיולי", "יומא", "מאפוקי", "יומא", "עיולי", "יומא", "כמה", "דמקדמינן", "ליה", "עדיף", "אפוקי", "יומא", "כמה", "דמאחרינן", "ליה", "עדיף", "כי", "היכי", "דלא", "להוי", "עלן", "כמשוי"]
def paragraph8 : List String := ["וסברי", "ב\"ש", "ברכת", "המזון", "טעונה", "כוס", "והא", "תנן", "בא", "להם", "יין", "לאחר", "המזון", "אם", "אין", "שם", "אלא", "אותו", "כוס", "בית", "שמאי", "אומרים", "מברך", "על", "היין", "ואחר", "כך", "מברך", "על", "המזון", "מאי", "לאו", "דמברך", "עילויה", "ושתי", "ליה", "לא", "דמברך", "עילויה", "ומנח", "ליה"]
def paragraph9 : List String := ["והאמר", "מר", "המברך", "צריך", "שיטעום", "דטעים", "ליה", "והאמר", "מר", "טעמו", "פגמו", "דטעים", "ליה", "בידיה"]
def paragraph10 : List String := ["והאמר", "מר", "כוס", "של", "ברכה", "צריך", "שיעור", "והא", "קא", "פחית", "ליה", "משיעוריה", "דנפיש", "ליה", "טפי", "משיעוריה"]
def paragraph11 : List String := ["והא", "אם", "אין", "שם", "אלא", "אותו", "כוס", "קתני", "תרי", "לא", "הוי", "ומחד", "נפיש"]
def paragraph13 : List String := ["ב\"ש", "אומרים", "וכו':"]
def paragraph14 : List String := ["ת\"ר", "ב\"ש", "אומרים", "נוטלין", "לידים", "ואח\"כ", "מוזגין", "את", "הכוס", "שאם", "אתה", "אומר", "מוזגין", "את", "הכוס", "תחלה", "גזרה", "שמא", "יטמאו", "משקין", "שאחורי", "הכוס", "מחמת", "ידיו", "ויחזרו", "ויטמאו", "את", "הכוס"]
def paragraph15 : List String := ["וליטמו", "ידים", "לכוס"]
def paragraph19 : List String := ["וניטמי", "למשקין", "שבתוכו", "הכא", "בכלי", "שנטמאו", "אחוריו", "במשקין", "עסקינן", "דתוכו", "טהור", "וגבו", "טמא", "דתנן", "כלי", "שנטמאו", "אחוריו", "במשקין", "אחוריו", "טמאים"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph19
def context52ap6 : List String := ["לא", "ס\"ד", "דקתני", "הכא", "במתניתין", "בית", "שמאי", "אומרים", "נר", "ומזון", "בשמים", "והבדלה", "ובית", "הלל", "אומרים", "נר", "ובשמים", "מזון", "והבדלה", "והתם", "בברייתא", "קתני", "אם", "אין", "לו", "אלא", "כוס", "אחד", "מניחו", "לאחר", "המזון", "ומשלשלן", "כולן", "לאחריו", "שמע", "מינה", "דבית", "שמאי", "היא", "ואליבא", "דרבי", "יהודה"]
def context52ap12 : List String := ["והא", "תני", "רבי", "חייא", "ב\"ש", "אומרים", "מברך", "על", "היין", "ושותהו", "ואחר", "כך", "מברך", "ברכת", "המזון", "אלא", "תרי", "תנאי", "ואליבא", "דב\"ש:"]
def context52ap16 : List String := ["ידים", "שניות", "הן", "ואין", "שני", "עושה", "שלישי", "בחולין", "אלא", "על", "ידי", "משקין"]
def context52bp1 : List String := ["תוכו", "ואוגנו", "ואזנו", "וידיו", "טהורין", "נטמא", "תוכו", "נטמא", "כולו"]
def preferEarly (entering : Bool) := entering
def saved (direct : Bool) (amount sip : Nat) := !direct && decide (sip < amount)
def throughLiquid (hands wet : Bool) := hands && wet
def wall (outer inner : Bool) := (outer || inner, inner)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context52ap6.drop 39).take 3 = ["ואליבא", "דרבי", "יהודה"]) else
  if p = «rabbi-chiyya» then decide ((context52ap12.drop 1).take 3 = ["תני", "רבי", "חייא"]) else
  false

theorem asymmetry  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 6 = ["עיולי", "יומא", "כמה", "דמקדמינן", "ליה", "עדיף"] ∧
     (words.drop 18).take 6 = ["אפוקי", "יומא", "כמה", "דמאחרינן", "ליה", "עדיף"]) ∧
    (preferEarly true = true ∧ preferEarly false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem tasting  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 66).take 5 = ["לא", "דמברך", "עילויה", "ומנח", "ליה"] ∧
     (words.drop 82).take 3 = ["דטעים", "ליה", "בידיה"]) ∧
    (saved false 5 1 = true ∧ saved true 5 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem amount (sip unitSize : Nat) :
    ((words.drop 97).take 4 = ["דנפיש", "ליה", "טפי", "משיעוריה"] ∧
     (words.drop 109).take 5 = ["תרי", "לא", "הוי", "ומחד", "נפיש"]) ∧
    (0 < sip → sip < unitSize → unitSize < unitSize + sip ∧ unitSize + sip < 2 * unitSize ∧ unitSize + sip - sip = unitSize) := by
  refine ⟨by decide, ?_⟩
  omega

theorem wash (dirty wet : Bool) :
    ((words.drop 114).take 3 = ["ב\"ש", "אומרים", "וכו':"] ∧
     (words.drop 120).take 6 = ["נוטלין", "לידים", "ואח\"כ", "מוזגין", "את", "הכוס"] ∧
     (words.drop 145).take 3 = ["וליטמו", "ידים", "לכוס"]) ∧
    (((context52ap16.drop 3).take 9 = ["ואין", "שני", "עושה", "שלישי", "בחולין", "אלא", "על", "ידי", "משקין"]) ∧ (throughLiquid dirty false = false ∧ throughLiquid false wet = false ∧ throughLiquid true wet = wet)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases dirty <;> cases wet <;> decide

theorem outside (outer : Bool) :
    ((words.drop 152).take 5 = ["בכלי", "שנטמאו", "אחוריו", "במשקין", "עסקינן"] ∧
     (words.drop 157).take 4 = ["דתוכו", "טהור", "וגבו", "טמא"]) ∧
    (((context52bp1.drop 0).take 9 = ["תוכו", "ואוגנו", "ואזנו", "וידיו", "טהורין", "נטמא", "תוכו", "נטמא", "כולו"]) ∧ (wall true false = (true,false) ∧ wall outer true = (true,true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases outer <;> decide

end Talmud.OneCupAtTheClose
