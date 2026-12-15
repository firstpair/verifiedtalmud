import VerifiedTalmud.Catalog
/-! 5b:14–15. Fix the omer’s admissibility on the altar. The objection identifies a distinct function of permitting the new crop. During the seventh year consider only aftergrowth, and use Rabbi Akiva’s independent prohibition on it. -/
namespace Talmud.OmerAsAnExceptionInTheSeventhYear
open Catalog

def paragraph14 : List String := ["אמר", "רב", "משום", "דאיכא", "למימר", "מנחת", "העומר", "תוכיח", "שאסורה", "להדיוט", "ומותרת", "לגבוה", "מה", "למנחת", "העומר", "שכן", "מתרת", "חדש"]
def paragraph15 : List String := ["בשביעית", "שביעית", "נמי", "שכן", "מתרת", "ספיחין", "בשביעית", "כר'", "עקיבא", "דאמר", "ספיחין", "אסורים", "בשביעית"]

def words : List String := paragraph14 ++ paragraph15
abbrev releasesCrop (seventh akiva : Bool) := !seventh || !akiva

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 2 = ["כר'", "עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 7 = ["מנחת", "העומר", "תוכיח", "שאסורה", "להדיוט", "ומותרת", "לגבוה"] ∧
     (words.drop 15).take 3 = ["שכן", "מתרת", "חדש"]) ∧
    (releasesCrop false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 12 = ["שביעית", "נמי", "שכן", "מתרת", "ספיחין", "בשביעית", "כר'", "עקיבא", "דאמר", "ספיחין", "אסורים", "בשביעית"]) ∧
    (releasesCrop s a = false ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.OmerAsAnExceptionInTheSeventhYear
