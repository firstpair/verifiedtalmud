import VerifiedTalmud.Catalog
/-! 70a:5. The flag says whether by intercourse. “The woman and her children shall be.” -/
namespace Talmud.SlaveNotAsOffspring
open Catalog

def words : List String := ["העבד", "פוסל", "משום", "ביאה", "כו':", "מ\"ט", "אמר", "קרא", "(שמות", "כא,", "ד)", "האשה", "וילדיה", "תהיה", "וגו':"]

abbrev disqualifies3262 (byIntercourse : Bool) : Bool := byIntercourse

theorem textualCase  :
    ((words.drop 0).take 5 = ["העבד", "פוסל", "משום", "ביאה", "כו':"]) ∧
    (disqualifies3262 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["האשה", "וילדיה", "תהיה"]) ∧
    (disqualifies3262 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveNotAsOffspring
