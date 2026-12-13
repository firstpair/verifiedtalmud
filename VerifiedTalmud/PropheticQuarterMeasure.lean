import VerifiedTalmud.Catalog
/-! 53a:5–7. TRANSMISSION Yaakov bar Idi traces the later court’s distinction to three prophets. Preserve the Hebrew conjunction and punctuation. -/
namespace Talmud.PropheticQuarterMeasure
open Catalog

def words : List String := ["אמר", "רבי", "יעקב", "בר", "אידי", "מפי", "שמועה", "אמרו", "מפי", "חגי", "זכריה", "ומלאכי:"]

def decode (s : String) : Option Person :=
  if s = "חגי" then some «haggai» else if s = "זכריה" then some «zechariah» else
    if s = "ומלאכי:" then some «malachi» else none

theorem attribution :
    (words.drop 9).filterMap decode = [«haggai»,«zechariah»,«malachi»] ∧
    ((words.drop 9).filterMap decode).Nodup := by decide

inductive Use where | teruma | offering | nazir | pesach deriving DecidableEq
def applies (p : Person) (half : Bool) (u : Use) :=
  p = «rabbi-yaakov-b-idi» ∧ (half = true ∨ u = .teruma ∨ u = .offering)

theorem difference (u : Use) :
    (applies «rabbi-yaakov-b-idi» true u ∧ ¬ applies «rabbi-yaakov-b-idi» false u) ↔ u = .nazir ∨ u = .pesach := by
  cases u <;> simp [applies]

theorem notUniform : ¬ ∃ r : Prop, ∀ u, applies «rabbi-yaakov-b-idi» false u ↔ r := by
  rintro ⟨r,h⟩
  have t := (h .nazir).mpr ((h .teruma).mp (by simp [applies]))
  simp [applies] at t

end Talmud.PropheticQuarterMeasure
