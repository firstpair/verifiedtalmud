import VerifiedTalmud.Catalog
/-! 12a:13. The number is the day of the animal’s life, counted with the night that begins it. The school of Rabbi Yishmael taught that on the eighth night it already enters the pen to be tithed; on the seventh it does not. The flags mark Rav Pappa’s view and a time at night. Rav Pappa: even if the time is counted from the evening, the night is not considered lacking time, as the eighth night shows; without his inference the night would not count. -/
namespace Talmud.EighthNightEntersThePen
open Catalog

def words : List String := ["רב", "פפא", "אמר", "אפילו", "תימא", "מאורתא", "לילה", "אין", "מחוסר", "זמן", "דתני", "דבי", "ר'", "ישמעאל", "ליל", "שמיני", "נכנס", "לדיר", "להתעשר"]

abbrev tithable (day : Nat) : Bool := decide (8 ≤ day)
abbrev nightCounts (pappaView atNight : Bool) : Bool := pappaView || !atNight

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 5 = ["ליל", "שמיני", "נכנס", "לדיר", "להתעשר"]) ∧
    (tithable 8 = true ∧ tithable 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["רב", "פפא", "אמר", "אפילו", "תימא", "מאורתא"]) ∧
    (nightCounts true n = true ∧ nightCounts false true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.EighthNightEntersThePen
