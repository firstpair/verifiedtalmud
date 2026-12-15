import VerifiedTalmud.Catalog
/-! 9b:2–3. Details: 0 is the blemish and redemption onto another animal, 1 the atonement through another guilt offering. If the issue is two bodies with one sanctity, the atonement detail is superfluous. If the issue is two sanctities in one body, the blemish detail is superfluous instead. -/
namespace Talmud.TwoBodiesOrTwoSanctities
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "מאי", "קא", "מיבעיא", "ליה", "אי", "ב'", "גופים", "וקדושה", "אחת", "תיבעי", "ליה", "בלא", "מתכפר"]
def paragraph3 : List String := ["אי", "ב'", "קדושות", "וגוף", "אחד", "תיבעי", "ליה", "בלא", "הומם"]

def words : List String := paragraph2 ++ paragraph3
abbrev superfluous (twoBodiesIssue : Bool) (detail : Nat) : Bool := if twoBodiesIssue then detail == 1 else detail == 0

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 9 = ["אי", "ב'", "גופים", "וקדושה", "אחת", "תיבעי", "ליה", "בלא", "מתכפר"]) ∧
    (superfluous true 1 = true ∧ superfluous true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 9 = ["אי", "ב'", "קדושות", "וגוף", "אחד", "תיבעי", "ליה", "בלא", "הומם"]) ∧
    (superfluous false 0 = true ∧ superfluous false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBodiesOrTwoSanctities
