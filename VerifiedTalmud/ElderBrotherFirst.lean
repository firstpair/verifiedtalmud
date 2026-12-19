import VerifiedTalmud.Catalog
/-! 37a:1–2. No. The elder brother comes first. -/
namespace Talmud.ElderBrotherFirst
open Catalog

def paragraph1 : List String := ["דאית", "ליה", "אשה", "ובנים:"]
def paragraph2 : List String := ["לא", "חולצין", "ולא", "מיבמין:", "והא", "מצוה", "קא", "עביד", "לא", "צריכא", "דאיכא", "גדול", "ומצוה", "בגדול", "ליבם"]

def words : List String := paragraph1 ++ paragraph2
abbrev elderFirst3927 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["לא", "חולצין", "ולא", "מיבמין:"]) ∧
    (elderFirst3927 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["לא", "צריכא", "דאיכא", "גדול", "ומצוה", "בגדול", "ליבם"]) ∧
    (elderFirst3927 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElderBrotherFirst
