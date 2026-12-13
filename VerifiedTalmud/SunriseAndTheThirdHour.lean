import VerifiedTalmud.Catalog
/-! 9b:9. Fixing a common start to isolate the deadlines in the discussion of Rabbi Eliezer and Rabbi Yehoshua, the later deadline adds exactly the times after sunrise through the third hour. If the blue-green distinction becomes possible later than the blue-white distinction, the time available under both with a shared sunrise limit begins at the later recognition. -/
namespace Talmud.SunriseAndTheThirdHour
open Catalog

def words : List String := ["מתני׳", "מאימתי", "קורין", "את", "שמע", "בשחרית", "משיכיר", "בין", "תכלת", "ללבן", "ר'", "אליעזר", "אומר", "בין", "תכלת", "לכרתי", "(וגומרה)", "עד", "הנץ", "החמה", "ר'", "יהושע", "אומר", "עד", "שלש", "שעות", "שכן", "דרך", "מלכים", "לעמוד", "בשלש", "שעות"]

def window (start stop current : Nat) := start ≤ current ∧ current ≤ stop

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["אליעזר", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 21).take 2 = ["יהושע", "אומר"]) else
  false

theorem textualCase (s r h t : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 17).take 3 = ["עד", "הנץ", "החמה"] ∧
     (words.drop 23).take 9 = ["עד", "שלש", "שעות", "שכן", "דרך", "מלכים", "לעמוד", "בשלש", "שעות"]) ∧
    (s ≤ r → (window s h t ∧ ¬window s r t ↔ r < t ∧ t ≤ h)) := by
  refine ⟨by decide, ?_⟩
  unfold window
  omega

theorem consequence (a b r t : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 4 = ["משיכיר", "בין", "תכלת", "ללבן"] ∧
     (words.drop 13).take 3 = ["בין", "תכלת", "לכרתי"] ∧
     (words.drop 17).take 3 = ["עד", "הנץ", "החמה"]) ∧
    (a ≤ b → (window a r t ∧ window b r t ↔ window b r t)) := by
  refine ⟨by decide, ?_⟩
  unfold window
  omega

end Talmud.SunriseAndTheThirdHour
