import VerifiedTalmud.Catalog
/-! 32b:3, 32b:6–7, 32b:8–10, 32b:11–13, 32b:16–18, 32b:19. Losing market time or suffering theft during the delay suffices as a possible financial loss. Either example challenges a categorical claim that loading never threatens property. In the proposed reply track assistance and gratuitous assistance separately. The owner’s refusal to join removes the latter even while the duty for pay remains. Aid with a gentile’s animal could also reflect concern for enmity. The wine exception is read as loading, not as a denial of aid to an animal already suffering. The same aid is compatible with two different grounds. The response invokes distress of the driver and presumes the owner accompanies the animal. Hold the driver fixed. Merely exchanging the owner of the cargo then leaves this consideration unchanged. For the stated friend and enemy case let true denote priority for unloading. Giving precedence to overcoming one’s inclination reverses that ordering. The reply confines the qualification about the enemy to the discussion of priorities. The continuation at 33a reads “collapsed under its burden” as excluding a habitual collapser, a standing animal and a burden beyond capacity. Test only the description, not the independent obligation to prevent suffering. -/
namespace Talmud.WhoseBurdenAndWhichTask
open Catalog

def paragraph3 : List String := ["וטעינה", "אין", "בה", "חסרון", "כיס", "מי", "לא", "עסקינן", "דאדהכי", "והכי", "בטיל", "משוקיה", "אי", "נמי", "אתו", "גנבי", "ושקלי", "כל", "מה", "דאיכא", "בהדיה"]
def paragraph6 : List String := ["תדע", "דצער", "בעלי", "חיים", "לאו", "דאורייתא", "דקתני", "רישא", "הלך", "וישב", "לו", "ואמר", "לו", "הואיל", "ועליך", "מצוה", "לפרוק", "פרוק", "פטור", "שנאמר", "עמו", "ואי", "סלקא", "דעתך", "צער", "בעלי", "חיים", "דאורייתא", "מה", "לי", "איתיה", "למריה", "בהדיה", "ומה", "לי", "כי", "ליתיה", "למריה", "בהדיה"]
def paragraph7 : List String := ["לעולם", "צער", "בעלי", "חיים", "דאורייתא", "מי", "סברת", "פטור", "פטור", "לגמרי", "ודלמא", "פטור", "בחנם", "וחייב", "בשכר", "וה\"ק", "רחמנא", "כי", "איתיה", "למריה", "בהדיה", "עבד", "גביה", "בחנם", "וכי", "ליתיה", "למריה", "בהדיה", "עבד", "גביה", "בשכר", "ולעולם", "צער", "בעלי", "חיים", "דאורייתא"]
def paragraph8 : List String := ["(סימ\"ן", "בהמ\"ת", "בהמ\"ת", "אוה\"ב", "שונ\"א", "רבצ\"ן)"]
def paragraph9 : List String := ["לימא", "מסייע", "ליה", "בהמת", "עובד", "כוכבים", "מטפל", "בה", "כבהמת", "ישראל", "אי", "אמרת", "בשלמא", "צער", "בעלי", "חיים", "דאורייתא", "משום", "הכי", "מטפל", "בה", "כבהמת", "ישראל", "אלא", "אי", "אמרת", "צער", "בעלי", "חיים", "לאו", "דאורייתא", "אמאי", "מטפל", "בה", "כבהמת", "ישראל", "התם", "משום", "איבה"]
def paragraph10 : List String := ["הכי", "נמי", "מסתברא", "דקתני", "אם", "היתה", "טעונה", "יין", "אסור", "אין", "זקוק", "לה", "אי", "אמרת", "בשלמא", "לאו", "דאורייתא", "משום", "הכי", "אין", "זקוק", "לה", "אלא", "אי", "אמרת", "דאורייתא", "אמאי", "אין", "זקוק", "לה", "ה\"ק", "ולהטעינה", "יין", "אסור", "אין", "זקוק", "לה"]
def paragraph11 : List String := ["תא", "שמע", "בהמת", "עובד", "כוכבים", "ומשאוי", "ישראל", "וחדלת", "ואי", "אמרת", "צער", "בעלי", "חיים", "דאורייתא", "אמאי", "וחדלת", "עזב", "תעזב", "מבעי", "ליה", "לעולם", "צער", "בעלי", "חיים", "דאורייתא", "התם", "בטעינה"]
def paragraph12 : List String := ["אי", "הכי", "אימא", "סיפא", "בהמת", "ישראל", "ומשאוי", "עובד", "כוכבים", "עזב", "תעזב", "ואי", "בטעינה", "אמאי", "עזב", "תעזב", "משום", "צערא", "דישראל"]
def paragraph13 : List String := ["אי", "הכי", "אפילו", "רישא", "נמי", "רישא", "בחמר", "עובד", "כוכבים", "סיפא", "בחמר", "ישראל", "מאי", "פסקת", "סתמא", "דמלתא", "איניש", "בתר", "חמריה", "אזיל"]
def paragraph16 : List String := ["ת\"ש", "אוהב", "לפרוק", "ושונא", "לטעון", "מצוה", "בשונא", "כדי", "לכוף", "את", "יצרו", "ואי", "סלקא", "דעתך", "צער", "בעלי", "חיים", "דאורייתא", "הא", "עדיף", "ליה", "אפ\"ה", "כדי", "לכוף", "את", "יצרו", "עדיף"]
def paragraph17 : List String := ["ת\"ש", "שונא", "שאמרו", "שונא", "ישראל", "ולא", "שונא", "עובד", "כוכבים", "אי", "אמרת", "צער", "בעלי", "חיים", "דאורייתא", "מה", "לי", "שונא", "ישראל", "ומה", "לי", "שונא", "עובד", "כוכבים"]
def paragraph18 : List String := ["מי", "סברת", "אשונא", "דקרא", "קאי", "אשונא", "דמתניתין", "קאי"]
def paragraph19 : List String := ["תא", "שמע"]

def words : List String := paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
def context33ap1 : List String := ["(שמות", "כג,", "ה)", "רובץ", "ולא", "רבצן", "רובץ", "ולא", "עומד", "תחת", "משאו", "ולא", "מפורק", "תחת", "משאו", "משאוי", "שיכול", "לעמוד", "בו", "ואי", "אמרת", "צער", "בעלי", "חיים", "דאורייתא", "מה", "לי", "רובץ", "ומה", "לי", "רבצן", "ומה", "לי", "עומד"]
def loss (market thieves : Bool) := market || thieves
def relief (owner : Bool) := (true, owner)
def assists (suffering enmity : Bool) := suffering || enmity
def driverCase (driverIsrael _cargoIsrael : Bool) := driverIsrael
def priority (overcomeInclination : Bool) := !overcomeInclination
def description (down habitual bears : Bool) := down && !habitual && bears

theorem lossInLoading (m t : Bool) :
    ((words.drop 10).take 6 = ["בטיל", "משוקיה", "אי", "נמי", "אתו", "גנבי"]) ∧
    (loss m t = false ↔ m = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

theorem payment (o : Bool) :
    ((words.drop 29).take 3 = ["הלך", "וישב", "לו"] ∧
     (words.drop 39).take 3 = ["פטור", "שנאמר", "עמו"] ∧
     (words.drop 71).take 4 = ["פטור", "בחנם", "וחייב", "בשכר"]) ∧
    ((relief o).1 = true ∧ ((relief o).2 = false ↔ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem alternateCause  :
    ((words.drop 97).take 4 = ["בהמ\"ת", "בהמ\"ת", "אוה\"ב", "שונ\"א"] ∧
     (words.drop 138).take 3 = ["התם", "משום", "איבה"] ∧
     (words.drop 172).take 6 = ["ולהטעינה", "יין", "אסור", "אין", "זקוק", "לה"]) ∧
    (assists false true = assists true false ∧ assists true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem mixedOwnership (d c : Bool) :
    ((words.drop 180).take 5 = ["בהמת", "עובד", "כוכבים", "ומשאוי", "ישראל"] ∧
     (words.drop 209).take 5 = ["בהמת", "ישראל", "ומשאוי", "עובד", "כוכבים"] ∧
     (words.drop 238).take 6 = ["סתמא", "דמלתא", "איניש", "בתר", "חמריה", "אזיל"]) ∧
    (driverCase d true = driverCase d false ∧ driverCase d c ≠ driverCase (!d) c) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem competingTasks (overcome : Bool) :
    ((words.drop 245).take 4 = ["אוהב", "לפרוק", "ושונא", "לטעון"] ∧
     (words.drop 266).take 5 = ["כדי", "לכוף", "את", "יצרו", "עדיף"] ∧
     (words.drop 274).take 2 = ["שונא", "ישראל"] ∧
     (words.drop 300).take 3 = ["אשונא", "דמתניתין", "קאי"]) ∧
    (priority overcome = true ↔ overcome = false) := by
  refine ⟨by decide, ?_⟩
  cases overcome <;> decide

theorem collapsed (d h b : Bool) :
    ((words.drop 303).take 2 = ["תא", "שמע"]) ∧
    (((context33ap1.drop 3).take 6 = ["רובץ", "ולא", "רבצן", "רובץ", "ולא", "עומד"] ∧ (context33ap1.drop 15).take 4 = ["משאוי", "שיכול", "לעמוד", "בו"]) ∧ (description d h b = true ↔ d = true ∧ h = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> cases b <;> decide

end Talmud.WhoseBurdenAndWhichTask
