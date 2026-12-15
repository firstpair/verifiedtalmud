import VerifiedTalmud.Catalog
/-! 49b:1–4. Waiting denotes a woman awaiting levirate marriage. Track the stated conclusion about the child separately from its reasons. Count the three listed categories without making claims about categories omitted from the baraita. -/
namespace Talmud.TheAdditionalCaseInTheAgreement
open Catalog

def paragraph1 : List String := ["ועל", "הסוטה", "שאין", "הולד", "ממזר"]
def paragraph2 : List String := ["נדה", "דהא", "תפסי", "בה", "קידושין", "שנאמר", "(ויקרא", "טו,", "כד)", "ותהי", "נדתה", "עליו", "אפי'", "בשעת", "נדתה", "תפסי", "בה", "קידושין"]
def paragraph3 : List String := ["סוטה", "נמי", "דהא", "תפסי", "בה", "קידושין"]
def paragraph4 : List String := ["תניא", "נמי", "הכי", "הכל", "מודים", "בבא", "על", "הנדה", "ועל", "הסוטה", "ועל", "שומרת", "יבם", "שאין", "הולד", "ממזר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
inductive CaseKind where | niddah | sota | waiting deriving DecidableEq
abbrev reasonGiven := [CaseKind.niddah, .sota]
abbrev agreed := reasonGiven ++ [.waiting]

theorem textualCase (k : CaseKind) :
    ((words.drop 5).take 5 = ["נדה", "דהא", "תפסי", "בה", "קידושין"] ∧
     (words.drop 23).take 6 = ["סוטה", "נמי", "דהא", "תפסי", "בה", "קידושין"] ∧
     (words.drop 39).take 6 = ["ועל", "שומרת", "יבם", "שאין", "הולד", "ממזר"]) ∧
    (k ∈ agreed ∧ k ∉ reasonGiven ↔ k = .waiting) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    ((words.drop 32).take 13 = ["הכל", "מודים", "בבא", "על", "הנדה", "ועל", "הסוטה", "ועל", "שומרת", "יבם", "שאין", "הולד", "ממזר"]) ∧
    (agreed.Nodup ∧ agreed.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAdditionalCaseInTheAgreement
