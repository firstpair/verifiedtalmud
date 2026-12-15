import VerifiedTalmud.Catalog
/-! 90a:2. Compare dyeing capacity in common units. The thresholds correspond to the shuttle sample for soaked dye and a small garment for dry material. Ask when some amount suffices only after soaking. Model the reported reluctance to soak a sample by the larger dry threshold. -/
namespace Talmud.TheDyerAndTheShuttleSample
open Catalog

def words : List String := ["קליפי", "אגוזין", "וקליפי", "רמונים", "סטיס", "ופואה", "כדי", "לצבוע", "בגד", "קטן:", "ורמינהי", "המוציא", "סמנים", "שרויין", "כדי", "לצבוע", "בהן", "דוגמא", "לאירא", "(הא", "איתמר", "עלה)", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לפי", "שאין", "אדם", "טורח", "לשרות", "סממנים", "לצבוע", "בהן", "דוגמא", "לאירא:"]

abbrev liable (soaked : Bool) (amount sample garment : Nat) := (if soaked then sample else garment) ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 22).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 25).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase (n s g : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 6).take 4 = ["כדי", "לצבוע", "בגד", "קטן:"] ∧
     (words.drop 11).take 8 = ["המוציא", "סמנים", "שרויין", "כדי", "לצבוע", "בהן", "דוגמא", "לאירא"]) ∧
    ((liable true n s g ∧ ¬ liable false n s g) ↔ s ≤ n ∧ n < g) := by
  refine ⟨by decide, ?_⟩
  simp [liable]

theorem consequence (s g : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 29).take 10 = ["לפי", "שאין", "אדם", "טורח", "לשרות", "סממנים", "לצבוע", "בהן", "דוגמא", "לאירא:"]) ∧
    ((∃ n, liable true n s g ∧ ¬ liable false n s g) ↔ s < g) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨n,h,k⟩; change s ≤ n at h; change ¬ g ≤ n at k; omega
  · intro h; exact ⟨s, Nat.le_refl s, Nat.not_le.mpr h⟩

end Talmud.TheDyerAndTheShuttleSample
