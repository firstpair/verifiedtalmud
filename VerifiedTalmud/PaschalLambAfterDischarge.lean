import VerifiedTalmud.Catalog
/-! 90a:19–22. Two sightings need seven clean days; three add an offering on the eighth. One step is left for each: sunset for one who immersed that day, the offering for one who lacks atonement. That he must have immersed is the assumption. -/
namespace Talmud.PaschalLambAfterDischarge
open Catalog

def paragraph19 : List String := ["מתני׳", "זב", "שראה", "שתי", "ראיות", "שוחטין", "עליו", "בשביעי", "ראה", "שלש", "שוחטין", "עליו", "בשמיני", "שלו"]
def paragraph20 : List String := ["שומרת", "יום", "כנגד", "יום", "שוחטין", "עליה", "בשני", "שלה", "ראתה", "שני", "ימים", "שוחטין", "עליה", "בשלישי"]
def paragraph21 : List String := ["והזבה", "שוחטין", "עליה", "בשמיני:"]
def paragraph22 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "שוחטין", "וזורקין", "על", "טבול", "יום", "ומחוסר", "כפורים"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev slaughterDay (sightings : Nat) : Nat := if 3 ≤ sightings then 8 else 7
abbrev slaughterFor (immersed : Bool) (stepsLeft : Nat) := immersed && decide (stepsLeft ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 34).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 36).take 3 = ["אמר", "רב", "שוחטין"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["ראה", "שלש", "שוחטין", "עליו", "בשמיני"]) ∧
    (slaughterDay 2 = 7 ∧ slaughterDay 3 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 6 = ["שוחטין", "וזורקין", "על", "טבול", "יום", "ומחוסר"]) ∧
    (slaughterFor true 1 = true ∧ slaughterFor false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLambAfterDischarge
