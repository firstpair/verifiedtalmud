import VerifiedTalmud.Catalog
/-! 111b:6–7. The derivation might apply only to a widower who already has a firstborn, leaving open whether a young man's first son takes a double share of his mother's estate. The first flag is that the estate is the father's; the second that the son is his father's first. The verse says the right of the firstborn is his: the man's, not the woman's, so the double share never applies to a mother's estate. -/
namespace Talmud.FirstbornRightIsTheMans
open Catalog

def paragraph6 : List String := ["ואכתי", "אימא", "הני", "מילי", "אלמון", "שנשא", "בתולה", "אבל", "בחור", "שנשא", "בתולה", "הכי", "נמי", "דשקיל"]
def paragraph7 : List String := ["אלא", "אמר", "רבא", "אמר", "קרא", "(דברים", "כא,", "יז)", "לו", "משפט", "הבכורה", "משפט", "הבכורה", "לאיש", "ולא", "משפט", "הבכורה", "לאשה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev takesDouble (fathersEstate firstOfFather : Bool) : Bool := fathersEstate && firstOfFather

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["אלמון", "שנשא", "בתולה"]) ∧
    (takesDouble true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 6 = ["משפט", "הבכורה", "לאיש", "ולא", "משפט", "הבכורה"]) ∧
    (takesDouble false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FirstbornRightIsTheMans
