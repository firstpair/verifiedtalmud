import VerifiedTalmud.Catalog
/-! 4a:18–20. The first flag says the knife was examined and given to him, the second that he transgresses only for appetite. One may eat what he slaughters with an examined knife, since he would not forsake the permitted for the forbidden. If the knife was not examined, he would not take the trouble to examine it himself, so his slaughter is forbidden. -/
namespace Talmud.ApostateGivenAnExaminedKnife
open Catalog

def paragraph18 : List String := ["גופא", "אמר", "רבא", "ישראל", "מומר", "אוכל", "נבילות", "לתיאבון", "בודק", "סכין", "ונותן", "לו", "ומותר", "לאכול", "משחיטתו"]
def paragraph19 : List String := ["מאי", "טעמא", "כיון", "דאיכא", "התירא", "ואיסורא", "לא", "שביק", "התירא", "ואכיל", "איסורא"]
def paragraph20 : List String := ["אי", "הכי", "כי", "לא", "בדק", "נמי", "מיטרח", "לא", "טרח"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev permitted (knifeChecked appetiteOnly : Bool) : Bool := knifeChecked && appetiteOnly

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["בודק", "סכין", "ונותן", "לו", "ומותר", "לאכול", "משחיטתו"]) ∧
    (permitted true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 7 = ["כי", "לא", "בדק", "נמי", "מיטרח", "לא", "טרח"]) ∧
    (permitted false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ApostateGivenAnExaminedKnife
