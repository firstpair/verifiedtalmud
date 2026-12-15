import VerifiedTalmud.Catalog
/-! 12a:9–10. A day's work in the sowing season is two days in the plowing season, so the measure is unclear. The number is the days of sowing work. Either a day in the plowing season, plowed and gone over again, or a day in the sowing season with a second pass; either way one season's day counts as two of the other. -/
namespace Talmud.DayOfPlowingAndDayOfSowing
open Catalog

def paragraph9 : List String := ["מאי", "בי", "רדו", "יומא", "אי", "יומא", "זרעא", "תרי", "יומא", "כרבא", "לא", "הוי", "אי", "יומא", "כרבא", "יומא", "דזרעא", "לא", "הוי"]
def paragraph10 : List String := ["אי", "בעית", "אימא", "יומא", "דכרבא", "דכריב", "ותני", "ואי", "בעית", "אימא", "יומא", "דזרעא", "בהדורי"]

def words : List String := paragraph9 ++ paragraph10
abbrev plowDays (sowDays : Nat) : Nat := 2 * sowDays

theorem textualCase (n : Nat) :
    ((words.drop 4).take 6 = ["אי", "יומא", "זרעא", "תרי", "יומא", "כרבא"]) ∧
    (plowDays 1 + n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold plowDays
  omega

theorem consequence (d : Nat) :
    ((words.drop 29).take 3 = ["יומא", "דזרעא", "בהדורי"]) ∧
    (plowDays d = d + d) := by
  refine ⟨by decide, ?_⟩
  unfold plowDays
  omega

end Talmud.DayOfPlowingAndDayOfSowing
