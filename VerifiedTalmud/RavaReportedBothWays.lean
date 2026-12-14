import VerifiedTalmud.Catalog
/-! 52a:16–17. A true first flag marks a creditable statement. The second flag stands for a practice of reporting everything. Rava then counts this statement as creditable too. The model does not decide whether it was reported. -/
namespace Talmud.RavaReportedBothWays
open Catalog

def paragraph16 : List String := ["אהדרוה", "קמיה", "דרבא", "אמר", "מבישותין", "אמרי", "קמייהו", "מטיבותין", "לא", "אמרי", "קמייהו"]
def paragraph17 : List String := ["והדר", "אמר", "רבא", "הני", "נמי", "טיבותין", "היא", "אמר", "קרא", "(ויקרא", "ו,", "יג)", "סלת", "מנחה", "תמיד", "הרי", "היא", "לך", "כמנחת", "תמידין"]

def words : List String := paragraph16 ++ paragraph17
abbrev reported (flattering : Bool) (always : Bool) := always || !flattering

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["מבישותין", "אמרי", "קמייהו", "מטיבותין", "לא", "אמרי", "קמייהו"]) ∧
    (reported f false = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["הני", "נמי", "טיבותין", "היא"]) ∧
    (reported true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavaReportedBothWays
