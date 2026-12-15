import VerifiedTalmud.Catalog
/-! 3a:12–13. Treat this as ritual authority to inspect. Ravina’s numbered identity is unspecified. Hold instruction fixed and vary prior expertise in signs and names. -/
namespace Talmud.ExpertiseAndUnderstandingAnExplanation
open Catalog

def paragraph12 : List String := ["הכל", "רואין", "את", "הנגעים", "הכל", "כשרין", "לראות", "את", "הנגעים", "לאתויי", "מאי", "לאתויי", "שאינו", "בקי", "בהן", "ובשמותיהן"]
def paragraph13 : List String := ["והאמר", "מר", "אינו", "בקי", "בהן", "ובשמותיהן", "אינו", "רואה", "את", "הנגעים", "אמר", "רבינא", "לא", "קשיא", "הא", "דמסברי", "ליה", "וסבר", "הא", "דמסברי", "ליה", "ולא", "סבר:"]

def words : List String := paragraph12 ++ paragraph13
abbrev eligible (expert taught understands : Bool) := expert || (taught && understands)

theorem textualCase (t u : Bool) :
    ((words.drop 11).take 5 = ["לאתויי", "שאינו", "בקי", "בהן", "ובשמותיהן"]) ∧
    (eligible false t u = true ↔ t = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases u <;> decide

theorem consequence (e : Bool) :
    ((words.drop 26).take 13 = ["אמר", "רבינא", "לא", "קשיא", "הא", "דמסברי", "ליה", "וסבר", "הא", "דמסברי", "ליה", "ולא", "סבר:"]) ∧
    ((eligible e true true ≠ eligible e true false) ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExpertiseAndUnderstandingAnExplanation
