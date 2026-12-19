import VerifiedTalmud.Catalog
/-! 24b:1–2. The flag says whether written for her. Invalid. -/
namespace Talmud.WhicheverIWantToDivorce
open Catalog

def paragraph1 : List String := ["יתר", "מיכן", "היו", "לו", "שתי", "נשים", "ושמותיהן", "שוות", "כתב", "לגרש", "את", "הגדולה", "לא", "יגרש", "בו", "את", "הקטנה"]
def paragraph2 : List String := ["יתר", "מיכן", "אמר", "ללבלר", "כתוב", "לאיזו", "שארצה", "אגרש", "פסול", "לגרש", "בו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid4053 (designated : Bool) : Bool := designated

theorem textualCase  :
    ((words.drop 8).take 9 = ["כתב", "לגרש", "את", "הגדולה", "לא", "יגרש", "בו", "את", "הקטנה"]) ∧
    (valid4053 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["לאיזו", "שארצה", "אגרש", "פסול", "לגרש", "בו:"]) ∧
    (valid4053 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhicheverIWantToDivorce
