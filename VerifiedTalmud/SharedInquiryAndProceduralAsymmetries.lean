import VerifiedTalmud.Catalog
/-! 32a:1, 32a:4–6, 32a:7, 32a:10, 32a:11–12, 32a:13–15, 32a:17. Use Rabbi Ḥanina’s distinction between the underlying common rule and its procedural relaxation in ordinary lending cases. The restricted move means reopening a verdict, intervention by someone who may argue only favorably, or reversal by an advocate for acquittal. During deliberation the restriction is directed against moving toward liability. Both proceedings must begin by day. Only the monetary verdict can be delivered at night. Limit the domain to persons otherwise fit to judge monetary cases. Let qualification stand for membership in the stated priestly, Levitical and Israelite classes. Let the numbers be the day of the underlying loan and the date recorded in the deed. Compare permitting delayed dating with requiring the two dates to agree. Use a strict ordering of loan, recorded day and year end. Release at year end leaves a positive interval even in this unusual example. The underlying challenge to strict inquiry remains. Track two distinct considerations in Rabbi Ḥanina’s explanation, a simpler procedure and preserving recourse for error. If both are needed for the proposed credit policy, eliminating recourse defeats the aim even with the first secured. -/
namespace Talmud.SharedInquiryAndProceduralAsymmetries
open Catalog

def paragraph1 : List String := ["מתני׳", "אחד", "דיני", "ממונות", "ואחד", "דיני", "נפשות", "בדרישה", "ובחקירה", "שנאמר", "(ויקרא", "כד,", "כב)", "משפט", "אחד", "יהיה", "לכם"]
def paragraph4 : List String := ["דיני", "ממונות", "מחזירין", "בין", "לזכות", "בין", "לחובה", "דיני", "נפשות", "מחזירין", "לזכות", "ואין", "מחזירין", "לחובה"]
def paragraph5 : List String := ["דיני", "ממונות", "הכל", "מלמדין", "זכות", "וחובה", "דיני", "נפשות", "הכל", "מלמדין", "זכות", "ואין", "הכל", "מלמדין", "חובה"]
def paragraph6 : List String := ["דיני", "ממונות", "המלמד", "חובה", "מלמד", "זכות", "והמלמד", "זכות", "מלמד", "חובה", "דיני", "נפשות", "המלמד", "חובה", "מלמד", "זכות", "אבל", "המלמד", "זכות", "אין", "יכול", "לחזור", "וללמד", "חובה"]
def paragraph7 : List String := ["דיני", "ממונות", "דנין", "ביום", "וגומרין", "בלילה", "דיני", "נפשות", "דנין", "ביום", "וגומרין", "ביום"]
def paragraph10 : List String := ["הכל", "כשרין", "לדון", "דיני", "ממונות", "ואין", "הכל", "כשרין", "לדון", "דיני", "נפשות", "אלא", "כהנים", "לוים", "וישראלים", "המשיאין", "לכהונה:"]
def paragraph11 : List String := ["גמ׳", "דיני", "ממונות", "מי", "בעינן", "דרישה", "וחקירה", "ורמינהו", "שטר", "שזמנו", "כתוב", "באחד", "בניסן", "בשמיטה", "ובאו", "עדים", "ואמרו", "היאך", "אתם", "מעידין", "על", "שטר", "זה", "והלא", "ביום", "פלוני", "עמנו", "הייתם", "במקום", "פלוני", "שטר", "כשר", "ועדיו", "כשרין", "חיישינן", "שמא", "איחרוהו", "וכתבוהו"]
def paragraph12 : List String := ["ואי", "סלקא", "דעתך", "בעינן", "דרישה", "וחקירה", "היכי", "חיישינן", "שמא", "איחרוהו", "וכתבוהו"]
def paragraph13 : List String := ["וליטעמיך", "תיקשי", "לך", "מתני'", "שטרי", "חוב", "המוקדמין", "פסולים", "והמאוחרים", "כשרין", "ואי", "סלקא", "דעתך", "בעינן", "דרישה", "וחקירה", "מאוחרין", "אמאי", "כשרין"]
def paragraph14 : List String := ["הא", "לא", "קשיא", "דעדיפא", "מינה", "קאמרינן", "דאפי'", "אחד", "בניסן", "בשמיטה", "דלא", "שכיחי", "אינשי", "דמוזפי", "דליכא", "למימר", "שמא", "איחרוהו", "וכתבוהו", "דלא", "מרע", "לשטריה", "אפ\"ה", "כיון", "דשביעית", "סופה", "משמטת", "מכשרינן"]
def paragraph15 : List String := ["מ\"מ", "קשיא:", "סימן", "חרפ\"ש:"]
def paragraph17 : List String := ["אלא", "מעתה"]
def context32ap16 : List String := ["א\"ר", "חנינא", "דבר", "תורה", "אחד", "דיני", "ממונות", "ואחד", "דיני", "נפשות", "בדרישה", "ובחקירה", "שנאמר", "משפט", "אחד", "יהיה", "לכם", "ומה", "טעם", "אמרו", "דיני", "ממונות", "לא", "בעינן", "דרישה", "וחקירה", "כדי", "שלא", "תנעול", "דלת", "בפני", "לוין"]
def context32bp1 : List String := ["טעו", "לא", "ישלמו", "כל", "שכן", "שתנעול", "דלת", "בפני", "לווין"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph17

def inquiry (capital relaxed : Bool) := capital || !relaxed
def permittedDirection (capital adverse restrictedMove : Bool) :=
  !(capital && adverse && restrictedMove)
def hearing (capital startDay finishDay : Bool) :=
  startDay && (!capital || finishDay)
def eligible (capital qualified : Bool) := !capital || qualified
def documentPossible (loan signed : Nat) := decide (loan ≤ signed)
def protectedCredit (simple recourse : Bool) := simple && recourse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((context32ap16.drop 1).take 3 = ["חנינא", "דבר", "תורה"]) else
  false

theorem oneStandard (r : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 1).take 8 = ["אחד", "דיני", "ממונות", "ואחד", "דיני", "נפשות", "בדרישה", "ובחקירה"]) ∧
    (inquiry true r ≠ inquiry false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem oneWay (a m : Bool) :
    ((words.drop 26).take 5 = ["מחזירין", "לזכות", "ואין", "מחזירין", "לחובה"] ∧
     (words.drop 42).take 4 = ["ואין", "הכל", "מלמדין", "חובה"] ∧
     (words.drop 63).take 7 = ["המלמד", "זכות", "אין", "יכול", "לחזור", "וללמד", "חובה"]) ∧
    (permittedDirection true a m ≠ permittedDirection false a m ↔ a = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

theorem atNight (b f : Bool) :
    ((words.drop 70).take 6 = ["דיני", "ממונות", "דנין", "ביום", "וגומרין", "בלילה"] ∧
     (words.drop 76).take 6 = ["דיני", "נפשות", "דנין", "ביום", "וגומרין", "ביום"]) ∧
    (hearing true b f ≠ hearing false b f ↔ b = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem bench (q : Bool) :
    ((words.drop 93).take 6 = ["אלא", "כהנים", "לוים", "וישראלים", "המשיאין", "לכהונה:"]) ∧
    (eligible true q ≠ eligible false q ↔ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem datedRecord (l d : Nat) :
    ((words.drop 133).take 4 = ["חיישינן", "שמא", "איחרוהו", "וכתבוהו"] ∧
     (words.drop 143).take 5 = ["היכי", "חיישינן", "שמא", "איחרוהו", "וכתבוהו"]) ∧
    (documentPossible l d ≠ decide (l = d) ↔ l < d) := by
  refine ⟨by decide, ?_⟩
  simp [documentPossible] <;> omega

theorem sabbatical (l d release : Nat) :
    ((words.drop 152).take 6 = ["שטרי", "חוב", "המוקדמין", "פסולים", "והמאוחרים", "כשרין"] ∧
     (words.drop 190).take 5 = ["כיון", "דשביעית", "סופה", "משמטת", "מכשרינן"] ∧
     (words.drop 195).take 2 = ["מ\"מ", "קשיא:"]) ∧
    (l < d → d < release → documentPossible l d = true ∧ 0 < release - d ∧ release - d < release - l) := by
  refine ⟨by decide, ?_⟩
  simp [documentPossible] <;> omega

theorem lending (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (context32ap16.drop 26).take 6 = ["כדי", "שלא", "תנעול", "דלת", "בפני", "לוין"] ∧
     (context32bp1.drop 0).take 9 = ["טעו", "לא", "ישלמו", "כל", "שכן", "שתנעול", "דלת", "בפני", "לווין"] ∧
     (words.drop 199).take 2 = ["אלא", "מעתה"]) ∧
    (protectedCredit s true ≠ protectedCredit s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SharedInquiryAndProceduralAsymmetries
