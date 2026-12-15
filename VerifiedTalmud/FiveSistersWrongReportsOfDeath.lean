import VerifiedTalmud.Catalog
/-! 96a:4–6. k numbers the wives in order of marriage; each was married after a false report that the previous one died, alternating paternal and maternal sisters, so wives 1, 3 and 5 are not sisters of one another. The flag says the first wife truly died before the second marriage; then wives 2 and 4 are his lawful wives and 3 and 5 are forbidden as their sisters. -/
namespace Talmud.FiveSistersWrongReportsOfDeath
open Catalog

def paragraph4 : List String := ["מתני׳", "אמרו", "לו", "מתה", "אשתך", "ונשא", "אחותה", "מאביה", "מתה", "ונשא", "אחותה", "מאמה", "מתה", "ונשא", "אחותה", "מאביה", "מתה", "ונשא", "אחותה", "מאמה", "ונמצאו", "כולן", "קיימות", "מותר", "בראשונה", "ובשלישית", "ובחמישית", "ופוטרות", "צרותיהן"]
def paragraph5 : List String := ["ואסור", "בשניה", "וברביעית", "ואין", "ביאת", "אחת", "מהן", "פוטרת", "צרתה"]
def paragraph6 : List String := ["ואם", "בא", "על", "השניה", "לאחר", "מיתת", "הראשונה", "מותר", "בשניה", "וברביעית", "ופוטרות", "צרותיהן", "ואסור", "בשלישית", "ובחמישית", "ואין", "ביאת", "אחת", "מהן", "פוטרת", "צרתה:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev permittedWife (firstDiedBeforeSecond : Bool) (k : Nat) : Bool := (k % 2 == 0) == firstDiedBeforeSecond

theorem textualCase  :
    ((words.drop 23).take 4 = ["מותר", "בראשונה", "ובשלישית", "ובחמישית"]) ∧
    (permittedWife false 1 = true ∧ permittedWife false 3 = true ∧ permittedWife false 5 = true ∧ permittedWife false 2 = false ∧ permittedWife false 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 10 = ["ואם", "בא", "על", "השניה", "לאחר", "מיתת", "הראשונה", "מותר", "בשניה", "וברביעית"]) ∧
    (permittedWife true 2 = true ∧ permittedWife true 4 = true ∧ permittedWife true 3 = false ∧ permittedWife true 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveSistersWrongReportsOfDeath
