import VerifiedTalmud.Catalog
/-! 41b:15–16. The flag says whether the ketuba is large. Her ketuba is large. -/
namespace Talmud.WickedWifeDivorced
open Catalog

def paragraph15 : List String := ["ואידך", "אשה", "רעה", "מצוה", "לגרשה"]
def paragraph16 : List String := ["ואידך", "זימנין", "דכתובתה", "מרובה", "אי", "נמי", "אית", "ליה", "בנים", "מינה", "ולא", "מצי", "מגרש", "לה"]

def words : List String := paragraph15 ++ paragraph16
abbrev divorce3685 (largeKetuba : Bool) : Bool := !largeKetuba

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואידך", "אשה", "רעה", "מצוה", "לגרשה"]) ∧
    (divorce3685 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["זימנין", "דכתובתה", "מרובה"]) ∧
    (divorce3685 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WickedWifeDivorced
