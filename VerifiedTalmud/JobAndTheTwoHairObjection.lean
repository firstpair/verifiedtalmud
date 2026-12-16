import VerifiedTalmud.Catalog
/-! 52b:1–2. Encode the distinct follicle premise in the quoted argument about the head. Among the two locations, the body alone admits a shared pair under this distinction. -/
namespace Talmud.JobAndTheTwoHairObjection
open Catalog

def paragraph1 : List String := ["איוב", "מן", "הסערה", "ויאמר", "אליו", "שוטה", "שבעולם", "הרבה", "נימין", "בראתי", "בראשו", "של", "אדם", "ולכל", "נימא", "ונימא", "בראתי", "לו", "גומא", "בפני", "עצמה", "שלא", "יהיו", "שתים", "יונקות", "מגומא", "אחת", "שאלמלא", "שתים", "יונקות", "מגומא", "אחת", "מכחיש", "מאור", "עיניו", "של", "אדם", "גומא", "בגומא", "לא", "נתחלף", "לי", "איוב", "באויב", "נתחלף", "לי"]
def paragraph2 : List String := ["לא", "קשיא", "הא", "בגופא", "הא", "ברישא"]

def words : List String := paragraph1 ++ paragraph2
abbrev compatible192 (head shared : Bool) := !(head && shared)

def inPassage (p : Person) : Bool :=
  if p = «job-of-uz» then decide ((words.drop 0).take 1 = ["איוב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «job-of-uz» = true ∧
     (words.drop 13).take 8 = ["ולכל", "נימא", "ונימא", "בראתי", "לו", "גומא", "בפני", "עצמה"]) ∧
    (compatible192 true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «job-of-uz» = true ∧
     (words.drop 46).take 6 = ["לא", "קשיא", "הא", "בגופא", "הא", "ברישא"]) ∧
    (compatible192 h true = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.JobAndTheTwoHairObjection
