import VerifiedTalmud.Catalog
/-! 37b:14–17. The flags mark that the claimant’s status is uncertain and that his opponents are certain heirs. There the burden lies on him. The same flags. Here both sides are uncertain, so neither bears the burden alone. -/
namespace Talmud.UncertainHeirAgainstUncertainBrothers
open Catalog

def paragraph14 : List String := ["סבור", "רבנן", "קמיה", "דרב", "משרשיא", "למימר", "מתניתין", "היא", "דתנן", "הוא", "אינו", "יורש", "אותם", "והם", "יורשין", "אותו"]
def paragraph15 : List String := ["והכא", "איפכא", "התם", "אמרי", "ליה", "אייתי", "ראיה", "ושקול"]
def paragraph16 : List String := ["הכא", "אמר", "להו", "אייתו", "ראיה", "ושקולו"]
def paragraph17 : List String := ["אמר", "להו", "רב", "משרשיא", "מי", "דמי", "התם", "אינהו", "ודאי", "ואיהו", "ספק", "הכא", "אידי", "ואידי", "ספק"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev mustProve (claimantUncertain othersCertain : Bool) : Bool := claimantUncertain && othersCertain

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 30).take 4 = ["אמר", "להו", "רב", "משרשיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 18).take 6 = ["התם", "אמרי", "ליה", "אייתי", "ראיה", "ושקול"]) ∧
    (mustProve true true = true ∧ mustProve false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (u c : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 41).take 4 = ["הכא", "אידי", "ואידי", "ספק"]) ∧
    (mustProve true false = false ∧ (mustProve u c = true → c = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases c <;> decide

end Talmud.UncertainHeirAgainstUncertainBrothers
