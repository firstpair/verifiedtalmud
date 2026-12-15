import VerifiedTalmud.Catalog
/-! 81a:12–13. Days and twilights are counted. If each sighting starts afresh, separate sightings never join; a continuous flow over three days does. She saw blood through two whole twilights, so no clean break separates the days. -/
namespace Talmud.FullZavaForRabbiYose
open Catalog

def paragraph12 : List String := ["אלא", "לרבי", "יוסי", "זבה", "גמורה", "היכי", "משכחת", "לה"]
def paragraph13 : List String := ["בשופעת", "אי", "בעית", "אימא", "כגון", "שראתה", "כל", "שני", "בין", "השמשות"]

def words : List String := paragraph12 ++ paragraph13
abbrev fullZava (days : Nat) (continuous : Bool) (twilights : Nat) : Bool := (continuous && decide (3 ≤ days)) || decide (2 ≤ twilights)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["לרבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 5 = ["זבה", "גמורה", "היכי", "משכחת", "לה"]) ∧
    (fullZava 3 true 0 = true ∧ fullZava 3 false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 6 = ["כגון", "שראתה", "כל", "שני", "בין", "השמשות"]) ∧
    (fullZava 0 false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FullZavaForRabbiYose
