import VerifiedTalmud.Catalog
/-! 11b:16. Measure the gap between the end of the earlier numbered hour and the start of the later one. The two examples differ by one whole hour whatever its length, before the small error is added. With a common small error and a positive unit length, a bound admits the first reconstruction alone exactly from that small error up to but excluding one hour plus the error. -/
namespace Talmud.AbayeAndTheTwoHourBoundaries
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "אביי", "כשתמצא", "לומר", "לדברי", "רבי", "מאיר", "אדם", "טועה", "משהו", "לדברי", "רבי", "יהודה", "אדם", "טועה", "שעה", "ומשהו", "לדברי", "ר\"מ", "אדם", "טועה", "משהו", "מעשה", "כי", "הוה", "או", "בסוף", "שתים", "הוה", "או", "בתחלת", "שלש", "וחד", "מינייהו", "טועה", "משהו", "לדברי", "רבי", "יהודה", "אדם", "טועה", "שעה", "ומשהו", "מעשה", "כי", "הוה", "או", "בסוף", "שלש", "או", "בתחלת", "חמש"]

def between (unit earlier later : Nat) := (later-earlier-1)*unit

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (u e : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 7 = ["או", "בסוף", "שתים", "הוה", "או", "בתחלת", "שלש"] ∧
     (words.drop 48).take 6 = ["או", "בסוף", "שלש", "או", "בתחלת", "חמש"]) ∧
    (between u 2 3 + u = between u 3 5 ∧ between u 3 5 + e = u+e) := by
  refine ⟨by decide, ?_⟩
  simp [between]

theorem consequence (u e b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["לדברי", "רבי", "מאיר", "אדם", "טועה", "משהו"] ∧
     (words.drop 12).take 7 = ["לדברי", "רבי", "יהודה", "אדם", "טועה", "שעה", "ומשהו"]) ∧
    ((between u 2 3+e ≤ b ∧ ¬ between u 3 5+e ≤ b) ↔ e ≤ b ∧ b < u+e) := by
  refine ⟨by decide, ?_⟩
  simp [between]

end Talmud.AbayeAndTheTwoHourBoundaries
