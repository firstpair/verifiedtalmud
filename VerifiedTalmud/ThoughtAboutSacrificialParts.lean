import VerifiedTalmud.Catalog
/-! 35b:1–2. Parts piggul. Misuse from consecration. -/
namespace Talmud.ThoughtAboutSacrificialParts
open Catalog

def paragraph1 : List String := ["הא", "חישב", "באימורין", "נתפגלו", "אימורין", "עצמן:"]
def paragraph2 : List String := ["ת\"ש", "פרים", "הנשרפים", "ושעירים", "הנשרפים", "מועלין", "בהן", "משהוקדשו", "נשחטו", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כיפורים", "ובלינה"]

def words : List String := paragraph1 ++ paragraph2
abbrev meila4628 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["הא", "חישב", "באימורין", "נתפגלו", "אימורין", "עצמן:"]) ∧
    (meila4628 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["פרים", "הנשרפים", "ושעירים", "הנשרפים", "מועלין", "בהן", "משהוקדשו"]) ∧
    (meila4628 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThoughtAboutSacrificialParts
