import VerifiedTalmud.Catalog
/-! 14a:1–2. Widths are in half-handbreadths. The Gemara objects that it needs a handbreadth and a half. The flag marks the clay plaster. A beam wide enough to hold a handbreadth can be widened by the other half handbreadth with clay on either side. -/
namespace Talmud.CrossBeamOfAHandbreadthAndAHalf
open Catalog

def paragraph1 : List String := ["גמ׳", "טפח", "טפח", "ומחצה", "בעי"]
def paragraph2 : List String := ["כיון", "דרחב", "לקבל", "טפח", "אידך", "חצי", "טפח", "מלבין", "ליה", "בטינא", "משהו", "מהאי", "גיסא", "ומשהו", "מהאי", "גיסא", "וקיימא"]

def words : List String := paragraph1 ++ paragraph2
abbrev beamWorks (widthHalfHb : Nat) (plastered : Bool) : Bool := widthHalfHb ≥ 3 || (widthHalfHb ≥ 2 && plastered)

theorem textualCase  :
    ((words.drop 1).take 4 = ["טפח", "טפח", "ומחצה", "בעי"]) ∧
    (beamWorks 3 false = true ∧ beamWorks 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 5).take 10 = ["כיון", "דרחב", "לקבל", "טפח", "אידך", "חצי", "טפח", "מלבין", "ליה", "בטינא"]) ∧
    (beamWorks 2 true = true ∧ beamWorks 1 p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.CrossBeamOfAHandbreadthAndAHalf
