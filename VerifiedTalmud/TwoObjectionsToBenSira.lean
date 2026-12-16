import VerifiedTalmud.Catalog
/-! 100b:4–5. The literal reading has a parallel about preserving trees. The homiletic reading teaches conduct. The discussion cites a similar rabbinic saying to challenge this proposed reason for rejecting the book. -/
namespace Talmud.TwoObjectionsToBenSira
open Catalog

def paragraph4 : List String := ["אי", "מפשטיה", "באורייתא", "נמי", "כתב", "(דברים", "כ,", "יט)", "לא", "תשחית", "את", "עצה", "אי", "מדרשא", "אורח", "ארעא", "קמ\"ל", "דלא", "ליבעול", "שלא", "כדרכה"]
def paragraph5 : List String := ["ואלא", "משום", "דכתיב", "בת", "לאביה", "מטמונת", "שוא", "מפחדה", "לא", "יישן", "בלילה", "בקטנותה", "שמא", "תתפתה", "בנערותה", "שמא", "תזנה", "בגרה", "שמא", "לא", "תינשא", "נישאת", "שמא", "לא", "יהיו", "לה", "בנים", "הזקינה", "שמא", "תעשה", "כשפים", "הא", "רבנן", "נמי", "אמרוה", "אי", "אפשר", "לעולם", "בלא", "זכרים", "ובלא", "נקבות", "אשרי", "מי", "שבניו", "זכרים", "אוי", "לו", "למי", "שבניו", "נקבות"]

def words : List String := paragraph4 ++ paragraph5
abbrev objection182 (literal parallel : Bool) := if literal then "Torah parallel" else if parallel then "rabbinic parallel" else "conduct"

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "מפשטיה", "באורייתא", "נמי", "כתב"] ∧
     (words.drop 12).take 5 = ["אי", "מדרשא", "אורח", "ארעא", "קמ\"ל"]) ∧
    (objection182 true false = "Torah parallel" ∧ objection182 false false = "conduct") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["ואלא", "משום", "דכתיב", "בת", "לאביה", "מטמונת", "שוא"] ∧
     (words.drop 52).take 4 = ["הא", "רבנן", "נמי", "אמרוה"]) ∧
    (objection182 false true = "rabbinic parallel") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoObjectionsToBenSira
