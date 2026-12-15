import VerifiedTalmud.Catalog
/-! 88a:9–10. The flags mark that the person is a wife and that she can protest (refusing support and keeping her earnings). The baraita includes members of the household in the master’s lamb except the wife who can protest. The flags mark that the person is a wife and that the person is like a wife (an adult who can refuse support). Rava extends the exception to the wife and all like her. -/
namespace Talmud.WifeAndAllWhoAreLikeHer
open Catalog

def paragraph9 : List String := ["חוץ", "מן", "האשה", "שיכולה", "למחות"]
def paragraph10 : List String := ["מאי", "שנא", "אשה", "אמר", "רבא", "אשה", "וכל", "דדמי", "לה"]

def words : List String := paragraph9 ++ paragraph10
abbrev includedInMasters (isWife canProtest : Bool) : Bool := !isWife && !canProtest
abbrev exceptionApplies (isWife likeWife : Bool) : Bool := isWife || likeWife

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  false

theorem textualCase (w p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["חוץ", "מן", "האשה", "שיכולה", "למחות"]) ∧
    (includedInMasters w p = true ↔ w = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (w l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["אשה", "וכל", "דדמי", "לה"]) ∧
    (exceptionApplies w l = false ↔ w = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.WifeAndAllWhoAreLikeHer
