import VerifiedTalmud.Catalog
/-! 51b:1–2. Compare the three Hebrew verbs directly at the first two cues on the descent. Each occurrence of the middle verb counts as one position regardless of the number of short sounds. The count stops at this arrival. -/
namespace Talmud.ThreeSignalsOnTheDescent
open Catalog

def paragraph1 : List String := ["באבוקות", "של", "אור", "שבידיהן", "ואומרים", "לפניהם", "דברי", "שירות", "ותושבחות", "והלוים", "בכנורות", "ובנבלים", "ובמצלתים", "ובחצוצרות", "ובכלי", "שיר", "בלא", "מספר", "על", "חמש", "עשרה", "מעלות", "היורדות", "מעזרת", "ישראל", "לעזרת", "נשים", "כנגד", "חמש", "עשרה", "(מעלות)", "שבתהלים", "שעליהן", "לוים", "עומדין", "בכלי", "שיר", "ואומרים", "שירה"]
def paragraph2 : List String := ["ועמדו", "שני", "כהנים", "בשער", "העליון", "שיורד", "מעזרת", "ישראל", "לעזרת", "נשים", "ושני", "חצוצרות", "בידיהן", "קרא", "הגבר", "תקעו", "והריעו", "ותקעו", "הגיעו", "למעלה", "עשירית", "תקעו", "והריעו", "ותקעו", "הגיעו", "לעזרה", "תקעו", "והריעו", "ותקעו"]

def words : List String := paragraph1 ++ paragraph2
abbrev signal111 (offset : Nat) := (paragraph2.drop offset).take 3
abbrev allSignals111 := signal111 15 ++ signal111 21 ++ signal111 26

theorem textualCase  :
    ((words.drop 18).take 4 = ["על", "חמש", "עשרה", "מעלות"] ∧
     (words.drop 52).take 5 = ["קרא", "הגבר", "תקעו", "והריעו", "ותקעו"] ∧
     (words.drop 57).take 6 = ["הגיעו", "למעלה", "עשירית", "תקעו", "והריעו", "ותקעו"]) ∧
    (signal111 15 = signal111 21 ∧ (signal111 15).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 52).take 2 = ["קרא", "הגבר"] ∧
     (words.drop 57).take 3 = ["הגיעו", "למעלה", "עשירית"] ∧
     (words.drop 63).take 5 = ["הגיעו", "לעזרה", "תקעו", "והריעו", "ותקעו"]) ∧
    (signal111 26 = signal111 15 ∧ allSignals111.length = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSignalsOnTheDescent
