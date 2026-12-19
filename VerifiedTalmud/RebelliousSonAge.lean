import VerifiedTalmud.Catalog
/-! 68b:1–2. Asked. Not daughter. -/
namespace Talmud.RebelliousSonAge
open Catalog

def paragraph1 : List String := ["מתני׳", "בן", "סורר", "ומורה", "מאימתי", "נעשה", "בן", "סורר", "ומורה"]
def paragraph2 : List String := ["משיביא", "שתי", "שערות", "ועד", "שיקיף", "זקן", "התחתון", "ולא", "העליון", "אלא", "שדברו", "חכמים", "בלשון", "נקיה", "שנאמר", "(דברים", "כא,", "יח)", "כי", "יהיה", "לאיש", "בן", "בן", "ולא", "בת", "בן", "ולא", "איש", "קטן", "פטור", "שלא", "בא", "לכלל", "מצות:"]

def words : List String := paragraph1 ++ paragraph2
abbrev daughter4802 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 4 = ["בן", "סורר", "ומורה", "מאימתי"]) ∧
    (daughter4802 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 3 = ["בן", "ולא", "בת"]) ∧
    (daughter4802 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RebelliousSonAge
