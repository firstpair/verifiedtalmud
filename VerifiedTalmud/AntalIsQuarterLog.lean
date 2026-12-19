import VerifiedTalmud.Catalog
/-! 58b:3–4. Quarter. The flag says whether the movable gutter. -/
namespace Talmud.AntalIsQuarterLog
open Catalog

def paragraph3 : List String := ["כתיב", "אפיתחא", "דקפוטקיא", "אנפק", "אנבג", "אנטל", "ואיזהו", "אנטל", "זהו", "רביעית", "של", "תורה:"]
def paragraph4 : List String := ["מתני׳", "המרזב", "אין", "לו", "חזקה", "ויש", "למקומו", "חזקה", "המזחילה", "יש", "לה", "חזקה"]

def words : List String := paragraph3 ++ paragraph4
abbrev presumption5091 (gutter : Bool) : Bool := !gutter

theorem textualCase  :
    ((words.drop 6).take 6 = ["ואיזהו", "אנטל", "זהו", "רביעית", "של", "תורה:"]) ∧
    (presumption5091 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["המרזב", "אין", "לו", "חזקה", "ויש", "למקומו", "חזקה"]) ∧
    (presumption5091 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AntalIsQuarterLog
