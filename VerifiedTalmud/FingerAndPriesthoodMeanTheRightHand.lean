import VerifiedTalmud.Catalog
/-! 83a:13–14. The first flag marks that the Torah says “finger”, the second that it says “priesthood”. Either word requires the right hand. The flag marks an offering compared to the guilt offering. Its bones are permitted for use, and so are those of any offering listed with it. -/
namespace Talmud.FingerAndPriesthoodMeanTheRightHand
open Catalog

def paragraph13 : List String := ["בידו", "הימנית", "מדרבה", "בר", "בר", "חנה", "נפקא", "דאמר", "רבה", "בר", "בר", "חנה", "אמר", "ריש", "לקיש", "כל", "מקום", "שנאמר", "אצבע", "וכהונה", "אינו", "אלא", "ימין", "כדי", "נסבה"]
def paragraph14 : List String := ["אשם", "מה", "אשם", "עצמותיו", "מותרין", "אף", "כל", "עצמותיו", "מותרין"]

def words : List String := paragraph13 ++ paragraph14
abbrev rightHandOnly (finger priesthood : Bool) : Bool := finger || priesthood
abbrev bonesPermitted (likeGuilt : Bool) : Bool := likeGuilt

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 7).take 5 = ["דאמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (f p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 8 = ["כל", "מקום", "שנאמר", "אצבע", "וכהונה", "אינו", "אלא", "ימין"]) ∧
    (rightHandOnly true p = true ∧ rightHandOnly f true = true ∧ rightHandOnly false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 25).take 5 = ["אשם", "מה", "אשם", "עצמותיו", "מותרין"]) ∧
    (bonesPermitted g = g ∧ rightHandOnly g false = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FingerAndPriesthoodMeanTheRightHand
