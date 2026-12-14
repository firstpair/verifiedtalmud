import VerifiedTalmud.Catalog
/-! 23b:12–13. There is a good refutation, so as an a fortiori it falls; the flags mark a derivation by reasoning and an available refutation. The ruling comes as a reason, not as an a fortiori; had it come as one, it would be an a fortiori open to refutation. As a reason it stands whatever the refutation. -/
namespace Talmud.ReasonNotAFortiori
open Catalog

def paragraph12 : List String := ["אי", "הכי", "אמאי", "אין", "עליו", "תשובה", "תשובה", "מעלייתא", "היא"]
def paragraph13 : List String := ["הכי", "קאמר", "הא", "מילתא", "תיתי", "לה", "בתורת", "טעמא", "ולא", "תיתי", "לה", "בק\"ו", "דאי", "אתיא", "לה", "בתורת", "ק\"ו", "זהו", "ק\"ו", "שאין", "עליו", "תשובה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev standsUp (asReason refuted : Bool) : Bool := asReason || !refuted

theorem textualCase  :
    ((words.drop 0).take 9 = ["אי", "הכי", "אמאי", "אין", "עליו", "תשובה", "תשובה", "מעלייתא", "היא"]) ∧
    (standsUp false true = false ∧ standsUp false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 11).take 10 = ["הא", "מילתא", "תיתי", "לה", "בתורת", "טעמא", "ולא", "תיתי", "לה", "בק\"ו"]) ∧
    (standsUp true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReasonNotAFortiori
