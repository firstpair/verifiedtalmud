import VerifiedTalmud.Catalog
/-! 85b:1. The first test tracks permission to remarry by choice. This is a comparison of clauses alone. The subsequent teaching accepts either declaration of freedom or of belonging to oneself. -/
namespace Talmud.TwoFormsOfReleaseInGittin
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "ודן", "דיהוי", "ליכי", "מינאי", "ספר", "תירוכין", "ואגרת", "שבוקין", "וגט", "פטורין", "למהך", "להתנסבא", "לכל", "גבר", "דיתצביין", "גופו", "של", "גט", "שחרור", "הרי", "את", "בת", "חורין", "הרי", "את", "לעצמך:"]

abbrev releaseText (divorce marriage free own : Bool) := if divorce then marriage else free || own

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["למהך", "להתנסבא", "לכל", "גבר", "דיתצביין"]) ∧
    (releaseText true m false false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 7 = ["הרי", "את", "בת", "חורין", "הרי", "את", "לעצמך:"]) ∧
    (releaseText false m true false = true ∧ releaseText false m false true = true ∧ releaseText false m false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoFormsOfReleaseInGittin
