import VerifiedTalmud.Catalog
/-! 19a:17–18. The first flag marks that a pure kind of blood exists, the second an impure kind. A rebellious elder can dispute “between blood and blood” only if both exist; without a pure kind there is nothing to dispute. The first flag marks a red color, the second that the verse likens it to blood. The verse shows that blood is red, so a red flow is blood. Moab in the verse is the nation and names no person. -/
namespace Talmud.RedAsBloodInMoab
open Catalog

def paragraph17 : List String := ["אלא", "הכא", "אי", "דם", "טהור", "ליכא", "במאי", "פליגי"]
def paragraph18 : List String := ["וממאי", "דהני", "טהורין", "והני", "טמאין", "אמר", "רבי", "אבהו", "דאמר", "קרא", "(מלכים", "ב", "ג:כב)", "ויראו", "מואב", "את", "המים", "אדומים", "כדם", "למימרא", "דדם", "אדום", "הוא", "אימא", "אדום", "ותו", "לא"]

def words : List String := paragraph17 ++ paragraph18
abbrev disputePossible (pureExists impureExists : Bool) : Bool := pureExists && impureExists
abbrev isBlood (red likened : Bool) : Bool := red && likened

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 13).take 3 = ["אמר", "רבי", "אבהו"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 2).take 6 = ["אי", "דם", "טהור", "ליכא", "במאי", "פליגי"]) ∧
    (disputePossible false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 27).take 4 = ["למימרא", "דדם", "אדום", "הוא"]) ∧
    (isBlood true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RedAsBloodInMoab
