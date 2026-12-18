import VerifiedTalmud.Catalog
/-! 28a:11–15. The flags say whether the relative is maternal, whether the testimony favors him and whether the case is monetary. The doubled “fathers” covers maternal relatives. The doubled “shall be put to death” covers favorable testimony, and “one law” equates monetary with capital cases. -/
namespace Talmud.RelativesDisqualifiedEverywhere
open Catalog

def paragraph11 : List String := ["אשכחן", "קרובי", "האב", "קרובי", "האם", "מנלן", "אמר", "קרא", "אבות", "אבות", "תרי", "זימני", "אם", "אינו", "ענין", "לקרובי", "האב", "תניהו", "ענין", "לקרובי", "האם"]
def paragraph12 : List String := ["אשכחן", "לחובה", "לזכות", "מנא", "לן"]
def paragraph13 : List String := ["אמר", "קרא", "יומתו", "יומתו", "תרי", "זימני", "אם", "אינו", "ענין", "לחובה", "תנהו", "ענין", "לזכות"]
def paragraph14 : List String := ["אשכחן", "בדיני", "נפשות", "בדיני", "ממונות", "מנלן"]
def paragraph15 : List String := ["אמר", "קרא", "(ויקרא", "כד,", "כב)", "משפט", "אחד", "יהיה", "לכם", "משפט", "השוה", "לכם"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev disqualified2399 (maternal favorable monetary : Bool) : Bool := true

theorem textualCase (f m : Bool) :
    ((words.drop 8).take 13 = ["אבות", "אבות", "תרי", "זימני", "אם", "אינו", "ענין", "לקרובי", "האב", "תניהו", "ענין", "לקרובי", "האם"]) ∧
    (disqualified2399 true f m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (x f m : Bool) :
    ((words.drop 54).take 3 = ["משפט", "השוה", "לכם"]) ∧
    (disqualified2399 x f true = true ∧ disqualified2399 x true m = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases f <;> cases m <;> decide

end Talmud.RelativesDisqualifiedEverywhere
