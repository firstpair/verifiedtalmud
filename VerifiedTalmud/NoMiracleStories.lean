import VerifiedTalmud.Catalog
/-! 121b:3. A true flag marks an event regarded as miraculous. The verse continues with three days, night and day. Count them as three units. -/
namespace Talmud.NoMiracleStories
open Catalog

def words : List String := ["א\"ר", "מאיר", "מעשה", "באחד", "שנפל", "לבור", "הגדול", "וכו':", "תניא", "אמרו", "לו", "לרבי", "מאיר", "אין", "מזכירין", "מעשה", "נסים", "מאי", "מעשה", "נסים", "אילימא", "דלא", "אכיל", "ולא", "אישתי", "והכתיב", "(אסתר", "ד,", "טז)", "וצומו", "עלי", "ואל", "תאכלו", "ואל", "תשתו"]

abbrev admissible (miracle : Bool) := !miracle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["לרבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 4 = ["אין", "מזכירין", "מעשה", "נסים"]) ∧
    (admissible m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 29).take 6 = ["וצומו", "עלי", "ואל", "תאכלו", "ואל", "תשתו"]) ∧
    (d = 3 → d = 1 + 1 + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NoMiracleStories
