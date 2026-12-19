import VerifiedTalmud.Catalog
/-! 65a:11–12. The flag says whether collected. To townspeople. -/
namespace Talmud.LostShekels
open Catalog

def paragraph11 : List String := ["תנן", "התם", "בני", "העיר", "ששלחו", "את", "שקליהן", "ונגנבו", "או", "שאבדו", "אם", "נתרמה", "תרומה", "נשבעין", "לגזברין"]
def paragraph12 : List String := ["ואם", "לאו", "נשבעין", "לבני", "העיר", "ובני", "העיר", "שוקלין", "אחרים", "תחתיהן"]

def words : List String := paragraph11 ++ paragraph12
abbrev swearTreasurers4077 (collected : Bool) : Bool := collected

theorem textualCase  :
    ((words.drop 10).take 5 = ["אם", "נתרמה", "תרומה", "נשבעין", "לגזברין"]) ∧
    (swearTreasurers4077 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["ואם", "לאו", "נשבעין", "לבני", "העיר"]) ∧
    (swearTreasurers4077 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostShekels
